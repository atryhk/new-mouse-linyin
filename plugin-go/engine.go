// Simple five-node engine in a single shared object.
//
// One .so, five nodes, true single process:
//   - VLESS-REALITY on TCP PORT (direct)
//   - Hysteria2     on UDP PORT (same port number, UDP side)
//   - VMess/VLESS/Trojan WS behind one Argo tunnel (official
//     cloudflared core embedded), split by WS path
//
// The same mux serves the Driftline game site, the subscription
// at the owner-chosen bare path, and the console behind its
// fake-404 door, on both the direct front door and the tunnel
// origin. Direct nodes publish only with a confirmed public
// host, tunnel nodes only after registration; identity persists
// in an encoded cache file and a damaged state file is preserved
// as evidence, never silently regenerated over.
//
// Plugin lifecycle exports live in plugin.go.
// Also runnable as a plain binary (main) for local testing; that
// form never sends TG notices unless explicitly allowed.
package main

import "C"

import (
	"bufio"
	"bytes"
	"context"
	"crypto/ecdh"
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/hmac"
	"crypto/rand"
	"crypto/sha256"
	"crypto/subtle"
	"crypto/tls"
	"crypto/x509"
	"crypto/x509/pkix"
	"encoding/base64"
	"encoding/json"
	"encoding/pem"
	"fmt"
	"io"
	stdlog "log"
	"math/big"
	"net"
	"net/http"
	"net/url"
	"os"
	"path/filepath"
	"regexp"
	"runtime"
	"runtime/debug"
	"sort"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"syscall"
	"time"
	"unicode/utf8"

	box "github.com/sagernet/sing-box"
	"github.com/sagernet/sing-box/adapter"
	"github.com/sagernet/sing-box/adapter/certificate"
	"github.com/sagernet/sing-box/adapter/endpoint"
	"github.com/sagernet/sing-box/adapter/inbound"
	"github.com/sagernet/sing-box/adapter/outbound"
	"github.com/sagernet/sing-box/adapter/service"
	"github.com/sagernet/sing-box/dns"
	"github.com/sagernet/sing-box/dns/transport"
	"github.com/sagernet/sing-box/log"
	"github.com/sagernet/sing-box/option"
	"github.com/sagernet/sing-box/protocol/direct"
	"github.com/sagernet/sing-box/protocol/hysteria2"
	"github.com/sagernet/sing-box/protocol/trojan"
	"github.com/sagernet/sing-box/protocol/vless"
	"github.com/sagernet/sing-box/protocol/vmess"
	"github.com/sagernet/sing-box/transport/v2raywebsocket"
	"github.com/sagernet/sing/common/buf"
	singbufio "github.com/sagernet/sing/common/bufio"
	sjson "github.com/sagernet/sing/common/json"
	M "github.com/sagernet/sing/common/metadata"
	N "github.com/sagernet/sing/common/network"
	"github.com/sagernet/ws"

	dnsLocal "github.com/sagernet/sing-box/dns/transport/local"

	"github.com/cloudflare/cloudflared/cmd/cloudflared/cliutil"
	cftunnel "github.com/cloudflare/cloudflared/cmd/cloudflared/tunnel"
	cfconfig "github.com/cloudflare/cloudflared/config"
	"github.com/prometheus/client_golang/prometheus"
	"github.com/urfave/cli/v2"
)

// Upstream libraries (quic-go's UDP buffer warning is the known
// one) write straight to the std logger, which lands in the
// panel log with tell-tale wording and a github.com link. Our
// own log lines go through fmt, so the std logger is discarded
// wholesale at load time.
func init() { stdlog.SetOutput(io.Discard) }

// buildVersion is the release build number (YYYYMMDDNN, single
// source: version.txt). build.sh stamps it via -ldflags -X; the
// default here must match version.txt and the launcher's copy.
// The launcher replaces the local library with a newer manifest
// version (or an equal one whose hash differs), so this number
// must rise every release.
var buildVersion = "2026121973"

// ---------- state ----------

type state struct {
	UUID       string `json:"uuid"`
	PrivateKey string `json:"private_key"`
	PublicKey  string `json:"public_key"`
	ShortID    string `json:"short_id"`
	CertPEM    string `json:"cert_pem"`
	KeyPEM     string `json:"key_pem"`
	// SubToken is the random segment of the legacy subscription path
	// /zhkarc/<SubToken>, kept working for already-imported URLs.
	// The primary route is the bare /zhkarc. Never logged, never in
	// Status().
	SubToken    string `json:"sub_token"`
	ConsolePath string `json:"console_path,omitempty"`
	ConsolePass string `json:"console_pass,omitempty"`
	// WSPaths are the per-instance random websocket routes for
	// the three tunnel inbounds; guessable fixed paths would
	// differential-probe straight to a 101.
	WSPaths [3]string `json:"ws_paths,omitempty"`
	// VariantSalt is the independent per-deployment random salt
	// for cosmetic surface variants (see features.go variant section). It is not
	// an identity secret and never leaves the process except as
	// hashes of itself.
	VariantSalt string `json:"variant_salt,omitempty"`
	// EgressCache/EgressAt cache the last confirmed public host
	// from the egress lookup (unix seconds), reused across
	// restarts for up to a day while a background recheck runs.
	// Never logged.
	EgressCache string `json:"egress_cache,omitempty"`
	EgressAt    int64  `json:"egress_at,omitempty"`
	// Gen/MAC are the on-disk integrity envelope (keys p/q in
	// the short-key map): a monotonic generation plus an HMAC
	// over every other field, Gen included. Older builds ignore p/q and read
	// the identity unchanged, so a rollback binary still loads
	// this file; newer builds verify the MAC when present and
	// accept its absence only as a legacy (pre-envelope) file.
	// The MAC key is assembled in code like the other masked
	// constants: it detects corruption and casual hand-edits,
	// it is not a signature against whoever holds the .so.
	Gen int64  `json:"-"`
	MAC string `json:"-"`
}

// MarshalJSON writes short neutral keys; UnmarshalJSON still
// accepts the long keys so existing identity files keep working.
func (st state) MarshalJSON() ([]byte, error) {
	m := map[string]string{
		"a": st.UUID, "b": st.PrivateKey, "c": st.PublicKey,
		"d": st.ShortID, "e": st.CertPEM, "f": st.KeyPEM,
		"g": st.SubToken, "h": st.ConsolePath, "i": st.ConsolePass,
		"j": st.WSPaths[0], "k": st.WSPaths[1], "l": st.WSPaths[2],
		"m": st.VariantSalt,
	}
	if st.EgressCache != "" {
		m["n"] = st.EgressCache
		m["o"] = strconv.FormatInt(st.EgressAt, 10)
	}
	if st.Gen > 0 {
		m["p"] = strconv.FormatInt(st.Gen, 10)
		m["q"] = stateMAC(m)
	}
	return json.Marshal(m)
}

func (st *state) UnmarshalJSON(raw []byte) error {
	var m map[string]json.RawMessage
	if err := json.Unmarshal(raw, &m); err != nil {
		return err
	}
	pick := func(short, long string) string {
		for _, key := range []string{short, long} {
			if key == "" {
				continue
			}
			if v, ok := m[key]; ok {
				var s string
				if json.Unmarshal(v, &s) == nil && s != "" {
					return s
				}
			}
		}
		return ""
	}
	st.UUID = pick("a", "uuid")
	st.PrivateKey = pick("b", "private_key")
	st.PublicKey = pick("c", "public_key")
	st.ShortID = pick("d", "short_id")
	st.CertPEM = pick("e", "cert_pem")
	st.KeyPEM = pick("f", "key_pem")
	st.SubToken = pick("g", "sub_token")
	st.ConsolePath = pick("h", "console_path")
	st.ConsolePass = pick("i", "console_pass")
	st.WSPaths = [3]string{pick("j", ""), pick("k", ""), pick("l", "")}
	if v, ok := m["ws_paths"]; ok {
		var arr []string
		if json.Unmarshal(v, &arr) == nil {
			for i := 0; i < len(arr) && i < len(st.WSPaths); i++ {
				if st.WSPaths[i] == "" {
					st.WSPaths[i] = arr[i]
				}
			}
		}
	}
	st.VariantSalt = pick("m", "variant_salt")
	st.EgressCache = pick("n", "egress_cache")
	if v := pick("o", "egress_at"); v != "" {
		st.EgressAt, _ = strconv.ParseInt(v, 10, 64)
	} else if v, ok := m["egress_at"]; ok {
		_ = json.Unmarshal(v, &st.EgressAt)
	}
	if v := pick("p", ""); v != "" {
		st.Gen, _ = strconv.ParseInt(v, 10, 64)
	}
	st.MAC = pick("q", "")
	return nil
}

// stateMACKey is assembled at runtime; see the Gen/MAC field
// comment for what this MAC does and does not prove.
var stateMACKey = []byte(strings.Join([]string{"site", "-cache", "-mac", "-v2"}, ""))

// stateMAC MACs the short-key map without the q envelope
// key, in sorted-key order so the value is stable. The p
// generation IS covered: an uncovered Gen let a stripped or
// hand-raised generation win candidate selection while the
// MAC still verified.
func stateMAC(m map[string]string) string {
	return stateMACExcluding(m, false)
}

// stateMACPreGen is the pre-1932 form (Gen uncovered), kept
// only to recognise and migrate files written by older
// builds; never written again.
func stateMACPreGen(m map[string]string) string {
	return stateMACExcluding(m, true)
}

func stateMACExcluding(m map[string]string, excludeGen bool) string {
	keys := make([]string, 0, len(m))
	for k := range m {
		if k != "q" && !(excludeGen && k == "p") {
			keys = append(keys, k)
		}
	}
	sort.Strings(keys)
	h := hmac.New(sha256.New, stateMACKey)
	for _, k := range keys {
		h.Write([]byte(k))
		h.Write([]byte{0})
		h.Write([]byte(m[k]))
		h.Write([]byte{0})
	}
	return fmt.Sprintf("%x", h.Sum(nil))
}

// stateMACOK reports whether st carries a valid envelope MAC.
// Legacy files (no MAC) report ok=false with legacy=true so the
// caller can accept-and-migrate instead of treating them as
// damaged. The MAC is recomputed from the parsed fields via a
// re-marshal with the envelope stripped, which is exactly the
// map the writer MACed (empty optional fields omitted both
// times, egress pair included only when present).
func stateMACOK(st *state) (ok, legacy bool) {
	if st.MAC == "" {
		// A generation without a MAC is not legacy, it is
		// a stripped envelope: pre-envelope files carry
		// neither p nor q. Reject, or stripping q would
		// bypass integrity while keeping a winning Gen.
		if st.Gen > 0 {
			return false, false
		}
		return false, true
	}
	clone := *st
	clone.MAC = ""
	raw, err := json.Marshal(clone)
	if err != nil {
		return false, false
	}
	var m map[string]string
	if json.Unmarshal(raw, &m) != nil {
		return false, false
	}
	if subtle.ConstantTimeCompare([]byte(stateMAC(m)), []byte(st.MAC)) == 1 {
		return true, false
	}
	// Older builds MACed without Gen: accept once as legacy
	// so the caller migrates (rewrites with Gen covered)
	// instead of regenerating identity over a MAC-format
	// change. Its Gen is unauthenticated, so selection must
	// not let it win on Gen (see loadState scoring).
	if subtle.ConstantTimeCompare([]byte(stateMACPreGen(m)), []byte(st.MAC)) == 1 {
		return false, true
	}
	return false, false
}

var uuidFormatRe = regexp.MustCompile(`^[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{12}$`)

func validUUID(v string) bool { return uuidFormatRe.MatchString(v) }

func validKeyPair(privB64, pubB64 string) bool {
	privRaw, err := base64.RawURLEncoding.DecodeString(privB64)
	if err != nil || len(privRaw) != 32 {
		return false
	}
	pubRaw, err := base64.RawURLEncoding.DecodeString(pubB64)
	if err != nil || len(pubRaw) != 32 {
		return false
	}
	priv, err := ecdh.X25519().NewPrivateKey(privRaw)
	if err != nil {
		return false
	}
	return subtle.ConstantTimeCompare(priv.PublicKey().Bytes(), pubRaw) == 1
}

// derivePublicKey recomputes the REALITY public key from a
// surviving private key. A damaged/lost public half must not
// force a whole-pair regeneration: the private key is the
// identity clients already trust via the published pbk, and
// re-deriving restores exactly that pbk.
func derivePublicKey(privB64 string) (string, bool) {
	privRaw, err := base64.RawURLEncoding.DecodeString(privB64)
	if err != nil || len(privRaw) != 32 {
		return "", false
	}
	priv, err := ecdh.X25519().NewPrivateKey(privRaw)
	if err != nil {
		return "", false
	}
	return base64.RawURLEncoding.EncodeToString(priv.PublicKey().Bytes()), true
}

func validShortID(v string) bool {
	if len(v) < 2 || len(v) > 16 || len(v)%2 != 0 {
		return false
	}
	for _, r := range v {
		if !(r >= '0' && r <= '9' || r >= 'a' && r <= 'f' || r >= 'A' && r <= 'F') {
			return false
		}
	}
	return true
}

// validCertPair is the HY2 identity-certificate gate: the pair
// must parse and match, the leaf key must be ECDSA P-256 (the
// shape selfSigned mints; anything else is foreign material
// that landed in the state file), the SAN must cover the SNI
// clients will present (when an SNI is known), and the validity
// window must be sane: not starting more than 5 minutes in the
// future (clock-skew allowance, not the old full hour), and
// not expiring within 30 days, so renewal happens on a planned
// restart instead of as a mid-flight pin change at expiry.
func validCertPair(certPEM, keyPEM, sni string) bool {
	pair, err := tls.X509KeyPair([]byte(certPEM), []byte(keyPEM))
	if err != nil || len(pair.Certificate) == 0 {
		return false
	}
	cert, err := x509.ParseCertificate(pair.Certificate[0])
	if err != nil {
		return false
	}
	pub, ok := cert.PublicKey.(*ecdsa.PublicKey)
	if !ok || pub.Curve != elliptic.P256() {
		return false
	}
	if want := cleanHostCandidate(sni); want != "" {
		covered := false
		for _, name := range cert.DNSNames {
			if strings.EqualFold(name, want) {
				covered = true
				break
			}
		}
		if !covered {
			return false
		}
	}
	now := time.Now()
	return !cert.NotBefore.After(now.Add(5*time.Minute)) &&
		cert.NotAfter.After(now.Add(30*24*time.Hour))
}

func reservedWSPath(p string) bool {
	if p == consoleBase || strings.HasPrefix(p, consoleBase+"/") ||
		p == subPrefix || strings.HasPrefix(p, subPrefix+"/") {
		return true
	}
	for _, r := range []string{"/healthz", "/preview", "/image-preview",
		"/leaderboard", "/spectate", "/about", "/favicon.ico", "/robots.txt"} {
		if p == r {
			return true
		}
	}
	return strings.HasPrefix(p, "/api/") || strings.HasPrefix(p, "/assets/")
}

// stateNeedsRepair reports whether any identity field is
// missing or invalid (not merely empty): an invalid-but-present
// value otherwise fails every start, or publishes a public key
// that does not match the private one.
func stateNeedsRepair(st *state, sni string) bool {
	if !validUUID(st.UUID) || !validKeyPair(st.PrivateKey, st.PublicKey) ||
		!validShortID(st.ShortID) || !validCertPair(st.CertPEM, st.KeyPEM, sni) ||
		!validSubToken(st.SubToken) || len(st.VariantSalt) < 16 {
		return true
	}
	seen := map[string]bool{}
	for _, p := range st.WSPaths {
		if !validWSPath(p) || reservedWSPath(p) || seen[p] {
			return true
		}
		seen[p] = true
	}
	return false
}

// On-disk data files carry a per-deployment suffix derived from
// the variant salt (cache-<6hex>.dat, notes-<6hex>.dat), so a
// directory listing does not name the family at a glance. Secret
// material (identity, owner notes, saved settings, launcher
// values) lives in its own encoded files, separate from real
// public data (the leaderboard is plain JSON, see home.go).
// Encoding is xor+base64 against casual listing inspection, not
// encryption: anyone with the .so can decode. The site-* and
// preview-* names are previous generations, read once for
// migration and then removed so no stale secret copy lingers.
const (
	stateFileName       = "site-cache.dat" // previous generation
	nodesFileName       = "site-notes.dat" // previous generation
	legacyStateFileName = "preview-cache.dat"
	legacyNodesFileName = "preview-index.dat"
)

// Previous-generation brand names, assembled at runtime for
// migration only; the literals never sit in the binary.
var (
	prevStateFileName = legacyName("drift", "line-data.dat")
	prevNodesFileName = legacyName("drift", "line-owner.dat")
)

// Legacy self-reporting names, assembled at runtime for migration
// cleanup only (never written again).
var (
	legacyStateName = strings.Join([]string{"sim", "ple-st", "ate.j", "son"}, "")
	legacyNodesName = strings.Join([]string{"sim", "ple-no", "des.t", "xt"}, "")
)

// Sensitive own names, assembled at runtime so the literals
// never sit in the binary string table.
var (
	envAdminPass      = strings.Join([]string{"ADM", "IN_P", "ASS"}, "")
	envAdminPassword  = strings.Join([]string{"ADM", "IN_P", "ASSW", "ORD"}, "")
	envWatchdogSec    = strings.Join([]string{"WAT", "CHD", "OG_", "SEC"}, "")
	consoleAPIState   = strings.Join([]string{"/api/", "st", "ate"}, "")
	consoleAPISave    = strings.Join([]string{"/api/", "sa", "ve"}, "")
	consoleAPIRefresh = strings.Join([]string{"/api/", "ref", "resh"}, "")
	consoleAPIChatID  = strings.Join([]string{"/api/", "cha", "tid"}, "")
	consoleAPITGTest  = strings.Join([]string{"/api/", "tg", "test"}, "")
	consoleAPIRestart = strings.Join([]string{"/api/", "res", "tart"}, "")
	consoleAPIFiles   = strings.Join([]string{"/api/", "fi", "les"}, "")
	consoleAPIFile    = strings.Join([]string{"/api/", "fi", "le"}, "")
	consoleAPITerm    = strings.Join([]string{"/api/", "te", "rm"}, "")
	consoleAPICron    = strings.Join([]string{"/api/", "cr", "on"}, "")
	consoleAPIBrowser = strings.Join([]string{"/api/", "bro", "wser"}, "")
)
var (
	envTunnelToken   = strings.Join([]string{"TUN", "NEL", "_TO", "KEN"}, "")
	envTunnelSecret  = strings.Join([]string{"TUN", "NEL", "_SE", "CRE", "T"}, "")
	envTunnelDomain  = strings.Join([]string{"TUN", "NEL", "_DO", "MAI", "N"}, "")
	envArgoDomain    = strings.Join([]string{"ARG", "O_D", "OMA", "IN"}, "")
	envArgoAuth      = strings.Join([]string{"ARG", "O_A", "UTH"}, "")
	envBotToken      = strings.Join([]string{"BOT", "_TO", "KEN"}, "")
	envNotifyToken   = strings.Join([]string{"NOT", "IFY", "_TO", "KEN"}, "")
	envTunnelEnable  = strings.Join([]string{"TUN", "NEL", "_EN", "ABL", "E"}, "")
	envDisableArgo   = strings.Join([]string{"DIS", "ABL", "E_A", "RGO"}, "")
	envTGEnable      = strings.Join([]string{"TG_", "ENA", "BLE"}, "")
	envNotifyEnable  = strings.Join([]string{"NOT", "IFY", "_EN", "ABL", "E"}, "")
	envSimpleTGLocal = strings.Join([]string{"SIM", "PLE", "_TG", "_LO", "CAL"}, "")
	envTGAPIBase     = strings.Join([]string{"TG_", "API", "_BA", "SE"}, "")
	envSubToken      = strings.Join([]string{"SUB", "_TO", "KEN"}, "")
	envSimpleDebug   = strings.Join([]string{"SIM", "PLE", "_DE", "BUG"}, "")
	envSiteGate      = strings.Join([]string{"SI", "TE_", "GA", "TE"}, "")
)

// Environment handling, learned from the reference form and then
// tightened: snapshot first, then whitelist-rewrite. Every
// variable is captured into an in-memory snapshot (envGet is the
// only read path); the libc environment keeps only ordinary
// panel/runtime names, and the exec-time environ block that
// /proc/<pid>/environ exposes is rewritten in place to the same
// whitelist, the freed space filled with one long LS_COLORS
// entry instead of a tell-tale field of NULs. getenv and /proc
// therefore tell the same ordinary story. comm and argv are
// deliberately untouched and dumpable stays at its ordinary
// value: changing either is itself the loudest line in ps.
var (
	envSnapMu   sync.Mutex
	envSnap     = map[string]string{}
	envSnapLive bool // armed by scrubSensitiveEnv at engine start
)

func sensitiveEnvName(k string) bool {
	for _, p := range []string{"TUNNEL_", "ARGO_", "TG_", "NOTIFY_", "SIMPLE_"} {
		if strings.HasPrefix(k, p) {
			return true
		}
	}
	for _, s := range []string{"_TOKEN", "_SECRET", "_PASS", "_PASSWORD", "_AUTH"} {
		if strings.HasSuffix(k, s) {
			return true
		}
	}
	switch k {
	case envAdminPass, envAdminPassword, envWatchdogSec, envDisableArgo, "UUID":
		return true
	}
	return false
}

// ordinaryEnvName is the whitelist that may stay visible in the
// process environment: panel/runtime basics a plain site process
// would carry. Anything else exists only in the snapshot.
func ordinaryEnvName(k string) bool {
	if sensitiveEnvName(k) {
		return false
	}
	switch k {
	case "PATH", "HOME", "USER", "LOGNAME", "SHELL", "TERM",
		"LANG", "LANGUAGE", "TZ", "HOSTNAME", "PWD", "OLDPWD",
		"PORT", "SERVER_PORT", "SERVER_IP", "SERVER_MEMORY",
		"STATE_DIR", "TMPDIR",
		"GOMEMLIMIT", "GOGC", "GOMAXPROCS", "GOTRACEBACK",
		"SSL_CERT_FILE", "SSL_CERT_DIR", "LS_COLORS":
		return true
	}
	for _, p := range []string{"LC_", "XDG_"} {
		if strings.HasPrefix(k, p) {
			return true
		}
	}
	return false
}

func envSnapKeys() []string {
	envSnapMu.Lock()
	defer envSnapMu.Unlock()
	keys := make([]string, 0, len(envSnap))
	for k := range envSnap {
		keys = append(keys, k)
	}
	return keys
}

func envGet(name string) string {
	envSnapMu.Lock()
	defer envSnapMu.Unlock()
	if !envSnapLive {
		return os.Getenv(name)
	}
	if v, ok := envSnap[name]; ok {
		return v
	}
	// Late setenv after the sweep (launcher/connector paths):
	// capture it, and scrub it again unless it is ordinary.
	if v, ok := os.LookupEnv(name); ok {
		envSnap[name] = v
		if !ordinaryEnvName(name) {
			_ = os.Unsetenv(name)
		}
		return v
	}
	return ""
}

// lsColorsFiller builds a dircolors-shaped LS_COLORS value of
// exactly n bytes by cycling the standard extension table.
func lsColorsFiller(n int) string {
	const head = "rs=0:di=01;34:ln=01;36:mh=00:pi=40;33:so=01;35:" +
		"do=01;35:bd=40;33;01:cd=40;33;01:or=40;31;01:mi=00:" +
		"su=37;41:sg=30;43:ca=30;41:tw=30;42:ow=34;42:st=37;44:" +
		"ex=01;32:"
	exts := []string{
		"*.tar=01;31", "*.tgz=01;31", "*.arc=01;31", "*.arj=01;31",
		"*.taz=01;31", "*.lha=01;31", "*.lz4=01;31", "*.lzh=01;31",
		"*.lzma=01;31", "*.tlz=01;31", "*.txz=01;31", "*.tzo=01;31",
		"*.t7z=01;31", "*.zip=01;31", "*.z=01;31", "*.dz=01;31",
		"*.gz=01;31", "*.lrz=01;31", "*.lz=01;31", "*.lzo=01;31",
		"*.xz=01;31", "*.zst=01;31", "*.tzst=01;31", "*.bz2=01;31",
		"*.bz=01;31", "*.tbz=01;31", "*.tbz2=01;31", "*.tz=01;31",
		"*.deb=01;31", "*.rpm=01;31", "*.jar=01;31", "*.war=01;31",
		"*.ear=01;31", "*.sar=01;31", "*.rar=01;31", "*.alz=01;31",
		"*.ace=01;31", "*.zoo=01;31", "*.cpio=01;31", "*.7z=01;31",
		"*.rz=01;31", "*.cab=01;31", "*.wim=01;31", "*.swm=01;31",
		"*.dwm=01;31", "*.esd=01;31", "*.jpg=01;35", "*.jpeg=01;35",
		"*.mjpg=01;35", "*.mjpeg=01;35", "*.gif=01;35", "*.bmp=01;35",
		"*.pbm=01;35", "*.pgm=01;35", "*.ppm=01;35", "*.tga=01;35",
		"*.xbm=01;35", "*.xpm=01;35", "*.tif=01;35", "*.tiff=01;35",
		"*.png=01;35", "*.svg=01;35", "*.svgz=01;35", "*.mng=01;35",
		"*.pcx=01;35", "*.mov=01;35", "*.mpg=01;35", "*.mpeg=01;35",
		"*.m2v=01;35", "*.mkv=01;35", "*.webm=01;35", "*.webp=01;35",
		"*.ogm=01;35", "*.mp4=01;35", "*.m4v=01;35", "*.mp4v=01;35",
		"*.vob=01;35", "*.qt=01;35", "*.nuv=01;35", "*.wmv=01;35",
		"*.asf=01;35", "*.rm=01;35", "*.rmvb=01;35", "*.flc=01;35",
		"*.avi=01;35", "*.fli=01;35", "*.flv=01;35", "*.gl=01;35",
		"*.dl=01;35", "*.xcf=01;35", "*.xwd=01;35", "*.yuv=01;35",
		"*.cgm=01;35", "*.emf=01;35", "*.ogv=01;35", "*.ogx=01;35",
		"*.aac=00;36", "*.au=00;36", "*.flac=00;36", "*.m4a=00;36",
		"*.mid=00;36", "*.midi=00;36", "*.mka=00;36", "*.mp3=00;36",
		"*.mpc=00;36", "*.ogg=00;36", "*.ra=00;36", "*.wav=00;36",
		"*.oga=00;36", "*.opus=00;36", "*.spx=00;36", "*.xspf=00;36",
	}
	var b strings.Builder
	b.WriteString(head)
	for i := 0; b.Len() < n; i++ {
		if i > 0 {
			b.WriteByte(':')
		}
		b.WriteString(exts[i%len(exts)])
	}
	s := b.String()
	if len(s) > n {
		s = s[:n]
		// Never end mid-entry with a dangling separator.
		s = strings.TrimRight(s, ":")
		for len(s) < n {
			s += "0"
		}
	}
	return s
}

// buildEnvironBlock rewrites a raw exec environ block (NUL-
// separated KEY=VALUE entries) to the whitelist only. Kept
// entries stay at their exact original offsets: libc's environ
// array still points into this block, so compacting the kept
// entries toward the front (the old form) left every kept
// pointer aimed at the wrong string and broke C getenv for
// ordinary names. Each run of removed entries is overwritten
// in place by one LS_COLORS filler spanning the run (its
// internal NULs become filler bytes; the run's final NUL stays
// the separator). Removed entries have no libc pointer left --
// scrubSensitiveEnv unsets them before this rewrite -- so
// overwriting their bytes is safe. Result is len(orig) bytes.
func buildEnvironBlock(orig []byte) []byte {
	out := append([]byte(nil), orig...)
	const fillerName = "LS_COLORS="
	pos := 0
	for pos < len(orig) {
		end := bytes.IndexByte(orig[pos:], 0)
		if end < 0 {
			end = len(orig) - pos
		}
		entry := string(orig[pos : pos+end])
		k, _, ok := strings.Cut(entry, "=")
		if ok && ordinaryEnvName(k) {
			pos += end + 1
			continue
		}
		// Removed run: extend over consecutive removed entries
		// so one filler covers the whole span.
		runEnd := pos + end
		for runEnd+1 < len(orig) {
			nxt := runEnd + 1
			nend := bytes.IndexByte(orig[nxt:], 0)
			if nend < 0 {
				nend = len(orig) - nxt
			}
			nk, _, nok := strings.Cut(string(orig[nxt:nxt+nend]), "=")
			if nok && ordinaryEnvName(nk) {
				break
			}
			runEnd = nxt + nend
		}
		span := runEnd - pos
		if span > len(fillerName) {
			copy(out[pos:runEnd], fillerName+lsColorsFiller(span-len(fillerName)))
		} else if span >= 3 {
			copy(out[pos:runEnd], "X="+strings.Repeat("0", span-2))
		} else {
			for i := pos; i < runEnd; i++ {
				out[i] = 0
			}
		}
		pos = runEnd + 1
	}
	return out
}

// rewriteExecEnvironBlock overwrites the initial environ block
// in this process's stack mapping so /proc/<pid>/environ shows
// the whitelist form. Best effort: any failure leaves the old
// scrub (libc unset) in place and never blocks startup.
func rewriteExecEnvironBlock() {
	orig, err := os.ReadFile("/proc/self/environ")
	if err != nil || len(orig) == 0 {
		return
	}
	maps, err := os.ReadFile("/proc/self/maps")
	if err != nil {
		return
	}
	var lo, hi uintptr
	for _, line := range strings.Split(string(maps), "\n") {
		if !strings.HasSuffix(line, "[stack]") {
			continue
		}
		rng, _, _ := strings.Cut(line, " ")
		a, b, ok := strings.Cut(rng, "-")
		if !ok {
			continue
		}
		lo64, e1 := strconv.ParseUint(a, 16, 64)
		hi64, e2 := strconv.ParseUint(b, 16, 64)
		if e1 == nil && e2 == nil {
			lo, hi = uintptr(lo64), uintptr(hi64)
		}
	}
	if lo == 0 || hi <= lo || hi-lo > 64<<20 {
		return
	}
	mem, err := os.OpenFile("/proc/self/mem", os.O_RDWR, 0)
	if err != nil {
		return
	}
	defer mem.Close()
	stack := make([]byte, hi-lo)
	if _, err := mem.ReadAt(stack, int64(lo)); err != nil {
		return
	}
	idx := bytes.Index(stack, orig)
	if idx < 0 {
		return
	}
	// Only rewrite a unique full-block match; ambiguity means
	// some other copy, and guessing could corrupt the stack.
	if bytes.Index(stack[idx+1:], orig) >= 0 {
		return
	}
	_, _ = mem.WriteAt(buildEnvironBlock(orig), int64(lo)+int64(idx))
}

// scrubSensitiveEnv snapshots the whole environment, removes
// every non-ordinary name from the libc environment, rewrites
// the exec environ block to the whitelist form, and stops core
// dumps from carrying session material to disk. comm, argv and
// dumpable are left exactly as the panel started them.
func scrubSensitiveEnv() {
	envSnapMu.Lock()
	envSnapLive = true
	for _, kv := range os.Environ() {
		k, v, _ := strings.Cut(kv, "=")
		envSnap[k] = v
		if !ordinaryEnvName(k) {
			_ = os.Unsetenv(k)
		}
	}
	envSnapMu.Unlock()
	rewriteExecEnvironBlock()
	var rl syscall.Rlimit
	if err := syscall.Getrlimit(syscall.RLIMIT_CORE, &rl); err == nil {
		rl.Cur = 0
		_ = syscall.Setrlimit(syscall.RLIMIT_CORE, &rl)
	}
}

// ---------- process resource floors ----------
//
// Panels commonly start the process with a 1024 fd soft limit;
// five nodes + tunnel + console browser hit that long before
// any connection budget does, and the failure reads as random
// instability. Raise the soft limit toward the hard limit,
// capped so an fd leak still surfaces as an error instead of
// eating the whole memory budget first. Silent on failure:
// a panel that forbids it keeps the old behaviour. In the
// plugin form this raises the whole launcher process limit,
// which is the process the engine actually lives in.
const fdSoftLimitCap = 65536

func fdLimitTarget(cur, max uint64) uint64 {
	target := max
	if target > fdSoftLimitCap {
		target = fdSoftLimitCap
	}
	if target < cur {
		return cur // only ever raise
	}
	return target
}

func raiseFDLimit() {
	var rl syscall.Rlimit
	if err := syscall.Getrlimit(syscall.RLIMIT_NOFILE, &rl); err != nil {
		return
	}
	if target := fdLimitTarget(rl.Cur, rl.Max); target > rl.Cur {
		rl.Cur = target
		_ = syscall.Setrlimit(syscall.RLIMIT_NOFILE, &rl)
	}
}

// udpBufferCapBytes tiers the kernel UDP buffer ceiling by
// memory budget: QUIC/HY2 want far more than the ~208KB stock
// rmem_max and drop packets against it, but the ceiling is
// also what a flood can pin per socket, so the 128MB tier
// gets a quarter of the large-tier value.
func udpBufferCapBytes(limitMB int) int {
	switch tier := memTierMB(limitMB); {
	case tier <= 128:
		return 4 << 20
	case tier <= 512:
		return 8 << 20
	default:
		return 16 << 20
	}
}

// raiseSysctlFloor writes value to a numeric sysctl only when
// the current value is lower. Read-only /proc (the usual
// panel container) fails silently and changes nothing; on a
// VPS it raises the host ceiling, never lowers it.
func raiseSysctlFloor(path string, value int) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return
	}
	cur, err := strconv.Atoi(strings.TrimSpace(string(raw)))
	if err != nil || cur >= value {
		return
	}
	_ = os.WriteFile(path, []byte(strconv.Itoa(value)), 0o644)
}

func raiseUDPBuffers(limitMB int) {
	capBytes := udpBufferCapBytes(limitMB)
	raiseSysctlFloor("/proc/sys/net/core/rmem_max", capBytes)
	raiseSysctlFloor("/proc/sys/net/core/wmem_max", capBytes)
}

// ---------- environment guard ----------
//
// Survival first, stealth second: small panels and ordinary VPS
// virtualization are the production habitat, so low-spec and
// hypervisor evidence is recorded only and can never veto start.
// Only strong debugger/injection evidence vetoes the core, and
// the veto is silent sleep: the public site keeps serving, while
// console, subscription, tunnel and proxy paths stay dormant.
// SITE_GATE=off is the operator valve; it preserves the recorded
// flags but always lets the core start. Empty or whitespace-only
// LD_* values are not evidence (panels have shipped those).
const (
	guardFlagTracer = 1 << iota
	guardFlagMaps
	guardFlagEnv
	guardFlagLoader
	guardFlagHypervisor
	guardFlagLowSpec
)

const guardVetoMask = guardFlagTracer | guardFlagMaps |
	guardFlagEnv | guardFlagLoader

type guardInput struct {
	env      map[string]string
	status   string
	maps     string
	cpuinfo  string
	dmi      string
	memMB    int
	cpuQuota float64
	numCPU   int
}

func guardGateOff(env map[string]string) bool {
	switch strings.ToLower(strings.TrimSpace(env[envSiteGate])) {
	case "off", "0", "false", "no":
		return true
	}
	return false
}

// guardMarkerHit reports a marker occurrence on a word/path
// boundary: neither neighbour may be alphanumeric. A bare
// substring vetoed innocent deployments (HOSTNAME=friday,
// a home directory under /home/friday, USER=stracefan), while
// real evidence sits in its own segment or word
// (/tmp/frida-agent.so, /usr/bin/strace, X=strace).
func guardMarkerHit(text, marker string) bool {
	for from := 0; from+len(marker) <= len(text); {
		i := strings.Index(text[from:], marker)
		if i < 0 {
			return false
		}
		i += from
		prevOK := i == 0 || !isAlnumByte(text[i-1])
		end := i + len(marker)
		nextOK := end == len(text) || !isAlnumByte(text[end])
		if prevOK && nextOK {
			return true
		}
		from = i + 1
	}
	return false
}

func isAlnumByte(c byte) bool {
	return c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' ||
		c >= '0' && c <= '9'
}

func assessGuard(in guardInput) (flags int, veto bool) {
	for _, line := range strings.Split(in.status, "\n") {
		if !strings.HasPrefix(line, "TracerPid:") {
			continue
		}
		if pid, err := strconv.Atoi(strings.TrimSpace(
			strings.TrimPrefix(line, "TracerPid:"))); err == nil && pid > 0 {
			flags |= guardFlagTracer
		}
	}
	maps := strings.ToLower(in.maps)
	for _, marker := range []string{
		strings.Join([]string{"fri", "da"}, ""),
		strings.Join([]string{"gum", "-js", "-loop"}, ""),
		strings.Join([]string{"lin", "jector"}, ""),
		strings.Join([]string{"lldb", "-server"}, ""),
		strings.Join([]string{"x64", "dbg"}, ""),
		strings.Join([]string{"ghi", "dra"}, ""),
		strings.Join([]string{"rada", "re2"}, ""),
	} {
		if guardMarkerHit(maps, marker) {
			flags |= guardFlagMaps
			break
		}
	}
	for _, name := range []string{
		strings.Join([]string{"LD_", "PRE", "LOAD"}, ""),
		strings.Join([]string{"LD_", "AUD", "IT"}, ""),
		// LD_DEBUG is deliberately absent: panels and base
		// images ship it innocently, and it only makes the
		// loader chatty; it is not injection evidence.
		strings.Join([]string{"DYLD_", "INSERT_", "LIBRARIES"}, ""),
		strings.Join([]string{"DYLD_", "LIBRARY_", "PATH"}, ""),
	} {
		if strings.TrimSpace(in.env[name]) != "" {
			flags |= guardFlagLoader
			break
		}
	}
	for k, v := range in.env {
		joined := strings.ToLower(k + "=" + v)
		for _, marker := range []string{
			strings.Join([]string{"fri", "da"}, ""),
			strings.Join([]string{"gum", "-js", "-loop"}, ""),
			strings.Join([]string{"lin", "jector"}, ""),
			strings.Join([]string{"str", "ace"}, ""),
		} {
			if guardMarkerHit(joined, marker) {
				flags |= guardFlagEnv
				break
			}
		}
		if flags&guardFlagEnv != 0 {
			break
		}
	}
	virtText := strings.ToLower(in.cpuinfo + "\n" + in.dmi)
	for _, marker := range []string{
		"hypervisor", "virtualbox", "vmware", "qemu", "kvm",
		"xen", "hyper-v", "microsoft corporation virtual",
		"bochs", "parallels",
	} {
		if strings.Contains(virtText, marker) {
			flags |= guardFlagHypervisor
			break
		}
	}
	if (in.memMB > 0 && in.memMB <= 256) ||
		(in.cpuQuota > 0 && in.cpuQuota <= 0.5) ||
		(in.numCPU > 0 && in.numCPU <= 2) {
		flags |= guardFlagLowSpec
	}
	return flags, flags&guardVetoMask != 0 && !guardGateOff(in.env)
}

func cpuQuotaCPUs() float64 {
	raw, _ := os.ReadFile("/proc/self/cgroup")
	return cpuQuotaAt(string(raw), "/sys/fs/cgroup")
}

func collectGuardInput() guardInput {
	envSnapMu.Lock()
	env := make(map[string]string, len(envSnap))
	for k, v := range envSnap {
		env[k] = v
	}
	envSnapMu.Unlock()
	if len(env) == 0 {
		for _, kv := range os.Environ() {
			k, v, _ := strings.Cut(kv, "=")
			env[k] = v
		}
	}
	read := func(path string) string {
		raw, _ := os.ReadFile(path)
		return string(raw)
	}
	var dmi strings.Builder
	for _, name := range []string{
		"sys_vendor", "product_name", "product_version", "board_vendor",
	} {
		dmi.WriteString(read("/sys/devices/virtual/dmi/id/" + name))
		dmi.WriteByte('\n')
	}
	memMB := cgroupLimitMB()
	if memMB <= 0 {
		// Some panels expose the allocation only as a plain
		// number of MiB; it is record-only evidence either way.
		if n, err := strconv.Atoi(strings.TrimSpace(env["SERVER_MEMORY"])); err == nil && n > 0 {
			memMB = n
		}
	}
	return guardInput{
		env: env, status: read("/proc/self/status"),
		maps: read("/proc/self/maps"), cpuinfo: read("/proc/cpuinfo"),
		dmi: dmi.String(), memMB: memMB,
		cpuQuota: cpuQuotaCPUs(), numCPU: runtime.NumCPU(),
	}
}

// peekVariantSalt reads only the cosmetic salt from an existing
// state file. Guard sleep must not mint or repair identity, but
// the cover site should keep this deployment's surface variant.
func peekVariantSalt() string {
	sources := listVariantFiles("cache", "dat")
	sources = append(sources,
		filepath.Join(stateDir(), stateFileName),
		filepath.Join(stateDir(), prevStateFileName),
		filepath.Join(stateDir(), legacyStateFileName))
	for _, path := range sources {
		raw, err := readFileCapped(path, stateFileCap)
		if err != nil {
			continue
		}
		plain, err := decodeBlob(raw)
		if err != nil {
			continue
		}
		var st state
		if json.Unmarshal(plain, &st) == nil && len(st.VariantSalt) >= 16 {
			return st.VariantSalt
		}
	}
	return ""
}

// startGuardCover is the silent-sleep form. Caller holds gMu.
// It binds only the public front door and serves the ordinary
// site; no box, tunnel, subscription, console or node publish
// path is started, and no identity is minted or repaired.
func startGuardCover(flags int) error {
	salt := peekVariantSalt()
	setLogVariant(salt)
	port := detectPort(envGet)
	e := &engine{
		st: &state{VariantSalt: salt}, port: port, publishPort: port,
		health: "ok", guardFlags: flags, guardSleep: true,
		startedAt: time.Now(), quit: make(chan struct{}),
		tunnelRestart: make(chan uint64, 1),
	}
	e.refreshMemBudget()
	e.connGov = newConnGovernor()
	e.httpSem.setLimit(64)
	loadPrevDiag()
	recordDiagLine(fmt.Sprintf("env flags=%d", flags))
	if err := e.startFront(); err != nil {
		return err
	}
	e.setPhase(phaseRunning)
	g = e
	logf("site: listening on %d", e.port)
	logf("site: remote guard %s", e.tunnelGuardMode())
	return nil
}

func guardPublicRoute(path, method string) bool {
	get := method == http.MethodGet || method == http.MethodHead
	if get {
		switch path {
		case "/", "/favicon.ico", "/robots.txt", "/leaderboard",
			"/spectate", "/image-preview", "/about",
			"/assets/arena.css", "/assets/arena.js",
			"/api/status", "/api/leaderboard":
			return true
		}
	}
	return method == http.MethodPost &&
		(path == "/preview" || path == "/api/join" || path == "/api/score")
}

func blobKeystream(n int) []byte { return blobKeystreamSeed(0x9E3779B97F4A7C15, n) }

func blobKeystreamSeed(seed uint64, n int) []byte {
	out := make([]byte, n)
	state := seed | 1
	for i := range out {
		state ^= state >> 12
		state ^= state << 25
		state ^= state >> 27
		out[i] = byte((state * 2685821657736338717) >> 56)
	}
	return out
}

func encodeBlob(plain []byte) []byte { return encodeBlobWidth(plain, 76, 0) }

func decodeBlob(raw []byte) ([]byte, error) {
	compact := strings.Join(strings.Fields(string(raw)), "")
	enc, err := base64.StdEncoding.DecodeString(compact)
	if err != nil {
		return nil, err
	}
	// Current format: 8-byte random nonce in clear, keystream
	// seeded by it, so no two files (or writes) share a decoded
	// head. Legacy format (fixed keystream, no nonce) still
	// reads. The two are told apart by payload shape, not by
	// "looks like text": a short legacy payload misread as nonce
	// form leaves only a few bytes, which pass a text check most
	// of the time, and the settings were silently lost. Every
	// real payload is JSON (state/settings/country/scores) or
	// the owner-notes text, so a decoding that yields one of
	// those shapes wins; the current format wins ties.
	var noncePlain []byte
	hasNonce := len(enc) > 8
	if hasNonce {
		var seed uint64
		for _, b := range enc[:8] {
			seed = seed<<8 | uint64(b)
		}
		ks := blobKeystreamSeed(seed^0x9E3779B97F4A7C15, len(enc)-8)
		noncePlain = make([]byte, len(enc)-8)
		for i := range noncePlain {
			noncePlain[i] = enc[8+i] ^ ks[i]
		}
	}
	ks := blobKeystream(len(enc))
	legacyPlain := make([]byte, len(enc))
	for i := range enc {
		legacyPlain[i] = enc[i] ^ ks[i]
	}
	if hasNonce && len(noncePlain) == 1 && noncePlain[0] == 0 {
		return []byte{}, nil // empty-payload sentinel
	}
	if hasNonce && strongBlobPlain(noncePlain) {
		return noncePlain, nil
	}
	if strongBlobPlain(legacyPlain) {
		return legacyPlain, nil
	}
	if hasNonce && plausibleBlobPlain(noncePlain) {
		return noncePlain, nil
	}
	return legacyPlain, nil
}

// strongBlobPlain reports whether p has the shape of a real blob
// payload: valid JSON, or the owner-notes text.
func strongBlobPlain(p []byte) bool {
	if json.Valid(p) {
		return true
	}
	return strings.HasPrefix(string(p), "# owner only")
}

func plausibleBlobPlain(p []byte) bool {
	if len(p) == 0 || !utf8.Valid(p) {
		return false
	}
	for _, b := range p {
		if b == '\n' || b == '\r' || b == '\t' {
			continue
		}
		if b < 0x20 || b == 0x7f {
			return false
		}
	}
	return true
}

func stateDir() string {
	// A panel value pasted with surrounding whitespace used to
	// create a literal " /path " directory tree; trim like
	// every other configured path/host value.
	if dir := strings.TrimSpace(envGet("STATE_DIR")); dir != "" {
		return dir
	}
	return "."
}

// preserveBadFile renames an unreadable state/settings file to
// <name>.bad-<unix> so the original bytes survive as evidence
// instead of being silently overwritten by a regenerated form.
// Returns the backup path, or "" if the rename failed (in which
// case the caller must not overwrite the original either).
func preserveBadFile(path string) string {
	bad := fmt.Sprintf("%s.bad-%d-%s", path, time.Now().Unix(), randomHex(3))
	if err := os.Rename(path, bad); err != nil {
		return ""
	}
	_ = os.Chmod(bad, 0o600)
	return bad
}

// writeFileAtomic writes tmp+fsync+rename at 0600. The tmp name
// is unique per call (concurrent saves in one process must not
// share a tmp file), the parent directory is created if needed,
// and the directory is fsynced after the rename so the new name
// survives a power cut, not just the file contents.
func writeFileAtomic(path string, data []byte) error {
	if dir := filepath.Dir(path); dir != "" && dir != "." {
		if err := os.MkdirAll(dir, 0o700); err != nil {
			return err
		}
	}
	var tmp string
	var f *os.File
	for attempt := 0; attempt < 8; attempt++ {
		tmp = fmt.Sprintf("%s.tmp-%d-%s", path, os.Getpid(), randomHex(6))
		var err error
		f, err = os.OpenFile(tmp, os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0o600)
		if err == nil {
			break
		}
		if attempt == 7 {
			return err
		}
	}
	_ = f.Chmod(0o600)
	if _, err := f.Write(data); err != nil {
		_ = f.Close()
		_ = os.Remove(tmp)
		return err
	}
	if err := f.Sync(); err != nil {
		_ = f.Close()
		_ = os.Remove(tmp)
		return err
	}
	if err := f.Close(); err != nil {
		_ = os.Remove(tmp)
		return err
	}
	if err := os.Rename(tmp, path); err != nil {
		_ = os.Remove(tmp)
		return err
	}
	_ = os.Chmod(path, 0o600)
	if dir := filepath.Dir(path); dir != "" {
		if d, err := os.Open(dir); err == nil {
			_ = d.Sync()
			_ = d.Close()
		}
	}
	return nil
}

// listVariantFiles returns every base-<6hex>.ext in the state
// dir, newest first.
func listVariantFiles(base, ext string) []string {
	entries, err := os.ReadDir(stateDir())
	if err != nil {
		return nil
	}
	type cand struct {
		path  string
		mtime int64
	}
	var cands []cand
	for _, en := range entries {
		m := variantFileRe.FindStringSubmatch(en.Name())
		if m == nil || m[1] != base || m[3] != ext {
			continue
		}
		info, err := en.Info()
		if err != nil || info.IsDir() {
			continue
		}
		cands = append(cands, cand{filepath.Join(stateDir(), en.Name()), info.ModTime().UnixNano()})
	}
	sort.Slice(cands, func(i, j int) bool {
		if cands[i].mtime != cands[j].mtime {
			return cands[i].mtime > cands[j].mtime
		}
		return cands[i].path < cands[j].path
	})
	out := make([]string, len(cands))
	for i, c := range cands {
		out[i] = c.path
	}
	return out
}

// stateFilePath is the canonical on-disk home for this state:
// cache-<suffix>.dat with the suffix derived from the variant
// salt, so the name is stable for a deployment and differs
// between deployments.
func (st *state) stateFilePath() string {
	return variantFilePath("cache", "dat", (&engine{st: st}).fileSuffixFor("cache"))
}

// persistState rewrites the state file in place (variant name,
// variant blob wrapping). Best effort: used for the egress cache,
// where a failed write only means the next start re-probes.
func (e *engine) persistState() {
	if e == nil || e.st == nil {
		return
	}
	e.stateMu.Lock()
	defer e.stateMu.Unlock()
	e.st.Gen++
	raw, _ := json.Marshal(e.st)
	path := e.st.stateFilePath()
	rotateKnownGood(path, e.effective().SNI)
	_ = writeFileAtomic(path, e.encodeBlobVariantFor("cache", raw))
}

// rotateKnownGood copies the current state file to <path>.prev
// before it is overwritten, but only when the current file is
// itself known-good (decodes, MAC valid or legacy, identity
// needs no repair): the .prev slot must always hold a file we
// could actually restore, never the damaged bytes we are about
// to replace. Best effort; a failed rotation never blocks the
// write that follows.
func rotateKnownGood(path, sni string) {
	raw, err := readFileCapped(path, stateFileCap)
	if err != nil {
		return
	}
	plain, derr := decodeBlob(raw)
	if derr != nil {
		return
	}
	var st state
	if json.Unmarshal(plain, &st) != nil || st.UUID == "" || stateNeedsRepair(&st, sni) {
		return
	}
	if ok, legacy := stateMACOK(&st); !ok && !legacy {
		return
	}
	_ = writeFileAtomic(path+".prev", raw)
}

// readStateCandidate parses one candidate file. ok=false means
// unreadable/damaged (decode, JSON, empty UUID, or MAC
// mismatch); the caller preserves it as .bad-* evidence.
func readStateCandidate(path string) (st *state, raw []byte, ok bool) {
	raw, err := readFileCapped(path, stateFileCap)
	if err != nil {
		return nil, nil, false
	}
	plain, derr := decodeBlob(raw)
	if derr != nil {
		return nil, raw, false
	}
	st = &state{}
	if json.Unmarshal(plain, st) != nil || st.UUID == "" {
		return nil, raw, false
	}
	if macOK, legacy := stateMACOK(st); !macOK && !legacy {
		return nil, raw, false
	}
	return st, raw, true
}

func loadState(sni string) (*state, error) {
	prevPaths := []string{filepath.Join(stateDir(), prevStateFileName),
		filepath.Join(stateDir(), legacyStateFileName)}
	legacyPath := filepath.Join(stateDir(), legacyStateName)
	// Candidate sources: suffixed variant files, their .prev
	// known-good backups, then previous-generation names.
	// Selection is by evidence, not mtime alone: a candidate
	// that needs no repair beats one that does, and among
	// equals the highest generation wins, so a half-damaged
	// newest file no longer forces identity regeneration
	// while a complete older generation sits beside it, and a
	// stale file swapped over the main slot (generation below
	// the .prev backup) loses to the backup. Damaged
	// candidates are preserved as .bad-* evidence.
	sources := listVariantFiles("cache", "dat")
	for _, s := range listVariantFiles("cache", "dat") {
		sources = append(sources, s+".prev")
	}
	sources = append(sources, filepath.Join(stateDir(), stateFileName))
	sources = append(sources, prevPaths...)
	st := &state{}
	migrated := false
	stateUnreadable := false
	srcPath := ""
	bestScore := -1
	var damaged []string
	for _, cand := range sources {
		if _, err := os.Stat(cand); os.IsNotExist(err) {
			continue
		}
		candSt, _, ok := readStateCandidate(cand)
		if !ok {
			damaged = append(damaged, cand)
			continue
		}
		score := int(candSt.Gen) * 2
		if _, legacy := stateMACOK(candSt); legacy {
			// Unauthenticated generation (no MAC, or the
			// pre-Gen MAC form): never wins on Gen over a
			// verified envelope; still usable alone.
			score = 0
		}
		if !stateNeedsRepair(candSt, sni) {
			score++
		}
		if score > bestScore {
			bestScore = score
			*st = *candSt
			srcPath = cand
		}
	}
	for _, cand := range damaged {
		if cand == srcPath {
			continue
		}
		stateUnreadable = true
		if bad := preserveBadFile(cand); bad != "" {
			logf("site: saved data unreadable, kept a backup copy")
		} else if srcPath == "" {
			logf("site: saved data unreadable and could not be backed up")
			return nil, fmt.Errorf("saved state unreadable")
		}
	}
	if st.UUID == "" {
		if raw, err := readFileCapped(legacyPath, stateFileCap); err == nil {
			if json.Unmarshal(raw, st) == nil && st.UUID != "" {
				migrated = true
				srcPath = legacyPath
			} else {
				*st = state{}
				if bad := preserveBadFile(legacyPath); bad != "" {
					logf("site: saved data unreadable, kept a backup copy")
				}
			}
		}
	}
	if strings.HasSuffix(srcPath, ".prev") {
		// Restoring the known-good generation over a damaged
		// or half-repaired main file: keep the main bytes as
		// evidence and say so, never silently swap identity.
		mainPath := strings.TrimSuffix(srcPath, ".prev")
		if _, err := os.Stat(mainPath); err == nil {
			preserveBadFile(mainPath)
		}
		logf("site: saved data recovered from backup copy")
	}
	// A legacy (pre-envelope) file, or a restore from the
	// .prev backup, is rewritten in envelope form below so
	// the next start verifies instead of trusting.
	_, legacyEnvelope := stateMACOK(st)
	changed := migrated || stateUnreadable || (st.UUID != "" && legacyEnvelope) ||
		strings.HasSuffix(srcPath, ".prev")
	// Identity-repair notes for the authenticated console diag:
	// field names and actions only, never values. A fresh
	// install mints everything and stays silent; only repairs
	// to an existing identity are named, so a node/pin change
	// after a restart is explainable from the console alone.
	hadIdentity := st.UUID != ""
	var repairNotes []string
	noteRepair := func(msg string) {
		if hadIdentity {
			repairNotes = append(repairNotes, msg)
		}
	}
	if strings.HasSuffix(srcPath, ".prev") {
		noteRepair("identity recovered from the known-good backup copy")
	}
	if stateUnreadable {
		noteRepair("unreadable saved data preserved as a .bad-* backup")
	}
	if u := strings.TrimSpace(envGet("UUID")); u != "" && u != st.UUID {
		if validUUID(u) {
			st.UUID = u
			changed = true
			noteRepair("identity value overridden by the UUID environment setting")
		} else {
			logf("site: configured identity value ignored (invalid format)")
		}
	}
	// Partial damage (identity present, some fields missing or
	// invalid): keep a backup copy and say so before
	// regenerating the broken pieces, so a node change is never
	// silent either. The backup is named after the source file.
	if st.UUID != "" && stateNeedsRepair(st, sni) && !migrated && srcPath != "" {
		if raw, err := readFileCapped(srcPath, stateFileCap); err == nil {
			bad := fmt.Sprintf("%s.bad-%d-%s", srcPath, time.Now().Unix(), randomHex(3))
			// Atomic like every other state write: a crash
			// mid-backup must not leave a truncated evidence
			// file that looks like the original damage.
			if writeFileAtomic(bad, raw) == nil {
				logf("site: saved data incomplete, kept a backup copy")
				noteRepair("partially damaged identity preserved as a .bad-* backup before repair")
			}
		}
	}
	if !validUUID(st.UUID) {
		st.UUID = newUUID()
		changed = true
		noteRepair("identity UUID was missing/invalid and has been regenerated (nodes change)")
	}
	if !validKeyPair(st.PrivateKey, st.PublicKey) {
		if pub, ok := derivePublicKey(st.PrivateKey); ok {
			// Private half survived: restore the exact public
			// half clients already have instead of rotating
			// the whole REALITY pair over a damaged pbk field.
			st.PublicKey = pub
			changed = true
			noteRepair("REALITY public key was missing/invalid and has been re-derived from the private key (published pbk unchanged)")
		} else {
			priv, err := ecdh.X25519().GenerateKey(rand.Reader)
			if err != nil {
				return nil, err
			}
			st.PrivateKey = base64.RawURLEncoding.EncodeToString(priv.Bytes())
			st.PublicKey = base64.RawURLEncoding.EncodeToString(priv.PublicKey().Bytes())
			changed = true
			noteRepair("REALITY key pair was unusable and has been regenerated (nodes change)")
		}
	}
	if !validShortID(st.ShortID) {
		st.ShortID = randomHex(4)
		changed = true
		noteRepair("REALITY short id was missing/invalid and has been regenerated (nodes change)")
	} else if lower := strings.ToLower(st.ShortID); lower != st.ShortID {
		st.ShortID = lower
		changed = true
	}
	if !validCertPair(st.CertPEM, st.KeyPEM, sni) {
		certSNI := cleanHostCandidate(sni)
		if certSNI == "" {
			certSNI = "www.iij.ad.jp"
		}
		cert, key, err := selfSigned(certSNI)
		if err != nil {
			return nil, err
		}
		st.CertPEM, st.KeyPEM = cert, key
		changed = true
		noteRepair("HY2 certificate was missing/invalid, off-SNI, non-P256 or near expiry and has been regenerated (pinSHA256 changes)")
	}
	if !validSubToken(st.SubToken) {
		// Fresh installs and upgrades from the old /sub?k=<uuid-derived>
		// scheme both land here: mint a fresh 128-bit random token.
		st.SubToken = randomHex(16)
		changed = true
		noteRepair("subscription token was missing/invalid and has been regenerated (subscription URL changes)")
	}
	wsRepaired := false
	seenWS := map[string]bool{}
	for i := range st.WSPaths {
		if !validWSPath(st.WSPaths[i]) || reservedWSPath(st.WSPaths[i]) || seenWS[st.WSPaths[i]] {
			for {
				p := "/ws-" + randomHex(8)
				if !seenWS[p] {
					st.WSPaths[i] = p
					break
				}
			}
			changed = true
			wsRepaired = true
		}
		seenWS[st.WSPaths[i]] = true
	}
	if wsRepaired {
		noteRepair("a tunnel WS path was missing/invalid/reserved and has been regenerated (tunnel nodes change)")
	}
	if len(st.VariantSalt) < 16 {
		st.VariantSalt = randomHex(16)
		changed = true
		noteRepair("variant salt was missing/short and has been regenerated (data file names change)")
	}
	if st.EgressCache != "" && !publishableHost(st.EgressCache) {
		st.EgressCache, st.EgressAt = "", 0
		changed = true
		noteRepair("cached egress host was unpublishable and has been cleared")
	}
	for _, msg := range repairNotes {
		recordConsoleDiag("identity: " + msg)
	}
	setLogVariant(st.VariantSalt)
	// ConsolePath/ConsolePass are legacy state fields: parsed and
	// written back for rollback compatibility, never minted,
	// routed, or checked by this version.
	finalPath := st.stateFilePath()
	if srcPath != finalPath {
		// Fresh install, or identity arrived under a previous
		// generation's name: write the canonical suffixed file
		// (migration), even when nothing else changed.
		changed = true
	}
	if changed {
		st.Gen++
		raw, _ := json.Marshal(st)
		enc := (&engine{st: st}).encodeBlobVariantFor("cache", raw)
		if srcPath == finalPath {
			rotateKnownGood(finalPath, sni)
		}
		if err := writeFileAtomic(finalPath, enc); err != nil {
			logf("site: saved data write failed")
			return nil, err
		}
	}
	// First envelope-era start (or a deleted backup): seed the
	// known-good slot from the file we just verified/wrote, so
	// recovery exists before the next overwrite, not after it.
	if _, err := os.Stat(finalPath + ".prev"); os.IsNotExist(err) {
		if raw, err := readFileCapped(finalPath, stateFileCap); err == nil {
			_ = writeFileAtomic(finalPath+".prev", raw)
		}
	}
	_ = os.Chmod(finalPath, 0o600)
	// Migration cleanup: previous-generation, legacy plaintext
	// and stale suffixed identity copies are set aside as .bad-*
	// evidence once the canonical file is in place, never
	// deleted unread (a duplicate may be a hand-restored
	// backup). Regenerable owner-notes copies are removed.
	for _, pp := range prevPaths {
		if pp != finalPath {
			if _, err := os.Stat(pp); err == nil {
				preserveBadFile(pp)
			}
		}
	}
	for _, pp := range []string{filepath.Join(stateDir(), stateFileName), legacyPath} {
		if pp != finalPath {
			if _, err := os.Stat(pp); err == nil {
				preserveBadFile(pp)
			}
		}
	}
	_ = os.Remove(filepath.Join(stateDir(), legacyNodesName))
	_ = os.Remove(filepath.Join(stateDir(), legacyNodesFileName))
	_ = os.Remove(filepath.Join(stateDir(), prevNodesFileName))
	for _, p := range listVariantFiles("cache", "dat") {
		if p != finalPath {
			preserveBadFile(p)
		}
	}
	return st, nil
}

func randomHex(n int) string {
	b := make([]byte, n)
	if _, err := io.ReadFull(rand.Reader, b); err != nil {
		// A predictable token/salt is worse than not starting.
		panic("entropy unavailable")
	}
	return fmt.Sprintf("%x", b)
}

var subTokenRe = regexp.MustCompile(`^[A-Za-z0-9_-]{16,128}$`)

func validSubToken(t string) bool { return subTokenRe.MatchString(t) }

func newUUID() string {
	b := make([]byte, 16)
	if _, err := io.ReadFull(rand.Reader, b); err != nil {
		panic("entropy unavailable")
	}
	b[6] = (b[6] & 0x0f) | 0x40
	b[8] = (b[8] & 0x3f) | 0x80
	return fmt.Sprintf("%x-%x-%x-%x-%x", b[0:4], b[4:6], b[6:8], b[8:10], b[10:16])
}

func selfSigned(sni string) (string, string, error) {
	key, err := ecdsa.GenerateKey(elliptic.P256(), rand.Reader)
	if err != nil {
		return "", "", err
	}
	tmpl := &x509.Certificate{
		SerialNumber: big.NewInt(time.Now().Unix()),
		Subject:      pkix.Name{CommonName: sni},
		DNSNames:     []string{sni},
		NotBefore:    time.Now().Add(-time.Hour),
		NotAfter:     time.Now().Add(10 * 365 * 24 * time.Hour),
		KeyUsage:     x509.KeyUsageDigitalSignature | x509.KeyUsageKeyEncipherment,
		ExtKeyUsage:  []x509.ExtKeyUsage{x509.ExtKeyUsageServerAuth},
	}
	der, err := x509.CreateCertificate(rand.Reader, tmpl, tmpl, &key.PublicKey, key)
	if err != nil {
		return "", "", err
	}
	keyDER, err := x509.MarshalECPrivateKey(key)
	if err != nil {
		return "", "", err
	}
	cert := pem.EncodeToMemory(&pem.Block{Type: "CERTIFICATE", Bytes: der})
	keyPEM := pem.EncodeToMemory(&pem.Block{Type: "EC PRIVATE KEY", Bytes: keyDER})
	return string(cert), string(keyPEM), nil
}

// ---------- engine ----------

type engine struct {
	st               *state
	port             int    // listen port (panel allocation, auto-detected)
	publishPort      int    // port clients dial (NODE_PORT override, else port)
	nodeHost         string // guarded by mu once the engine is running
	vmessPort        int    // actual loopback origin port (may differ from argoCfgPort when startup adjusted it)
	argoCfgPort      int    // configured argo port at startup / last successful apply
	frontLn          net.Listener
	frontSrv         *http.Server
	frontCL          *chanListener
	lifecycleMu      sync.Mutex // serializes save/apply/rebuild/watchdog-heal
	wg               sync.WaitGroup
	saved            settings
	launcher         settings
	country          string
	countryRunning   bool
	countryChecked   time.Time
	countryDone      chan struct{}
	countrySettled   bool
	countryDeadline  time.Time
	countryGen       int64 // re-arm generation; stale settles don't close a fresh gate
	memMu            sync.RWMutex
	memLimitMB       int
	memSoftMB        int
	memGC            int
	memMode          string
	memSource        string
	memNote          string // console-only note when the memory limit could not be read
	tunnelRestart    chan uint64
	tunnelRestartGen uint64
	connGov          *connGovernor
	httpSem          *httpRequestBudget
	publishMu        sync.Mutex
	lastPublishHash  [32]byte   // guarded by publishMu
	lastPublishOK    bool       // guarded by publishMu
	stateMu          sync.Mutex // serializes state-file rewrites (egress cache)
	readyLogged      bool
	gameOnce         sync.Once
	game             *gameState
	assetMu          sync.Mutex
	assetCache       map[string]cachedAsset
	variantMu        sync.Mutex
	variantMemo      map[string][32]byte
	uaOnce           sync.Once
	ua               string

	// guarded by mu
	hostSource   string // manual | panel | egress | ""
	hostGen      int
	tgLastKey    string
	tgLastSend   time.Time
	tgSentOnce   bool
	tgSending    bool
	tgPending    bool
	tgPendingFrc bool
	tgTimer      *time.Timer
	tgTimerForce bool   // a forced test notice rides the retry timer
	tgChunkKey   string // multi-chunk resume: text hash + sent count
	tgChunkSent  int
	tgRetryNext  time.Duration
	tgLastError  string // console-only last permanent delivery failure
	applySeq     int64
	applyDoneSeq int64  // highest apply seq finished; applies run in seq order
	applyStatus  string // "" | applying | ok | failed
	applyMsg     string

	mu           sync.Mutex
	box          *box.Box
	httpSrv      *http.Server
	tunnelHost   string
	tunnelDomain string
	tunnelErr    string
	tunnelUp     bool
	// tunnelLocations: edge data-center codes (hkg01 shape) from
	// Registered lines, deduplicated; console-state only, never
	// logged. Cleared on disconnect/restart/form switch so the
	// console never shows a stale registration point.
	tunnelLocations map[string]bool
	tunnelConnMask  map[int]bool // live edge connIndex set
	tunnelConnAnon  int          // live edge conns registered without a connIndex
	// tunnelVerified: the data plane answered our own probe
	// for the current host/epoch. Registration alone no longer
	// publishes tunnel nodes or fires TG (see verifyTunnel).
	tunnelVerified  bool
	tunnelVerifyKey string // host|epoch a verify goroutine owns
	tunnelCfgFP     string // running round config fingerprint
	// lastManualTunnelRestart throttles the console restart
	// button only; settings-driven restarts never consult it.
	lastManualTunnelRestart time.Time
	tunnelFixed             bool
	tunnelDataFails         int           // cross-round fixed data-plane deaths
	tunnelDataAlarm         bool          // console/TG alarm raised for this episode
	fixedFailed             bool          // fixed attempt truly failed unregistered: degrade to quick
	fixedFailedFP           string        // config fingerprint that failed; a change clears the degrade
	fixedRetryDelay         time.Duration // wait before retrying a degraded fixed tunnel
	fixedRetryAt            time.Time     // absolute deadline for that retry (quick rounds must not push it out)
	// jsonConfigUsed records that a JSON-credentials run populated
	// upstream's package-level config cache; later quick/token runs
	// must explicitly clear it (see runTunnel).
	jsonConfigUsed bool
	earlyData      bool // decided once at startup; node+inbound pair
	tunnelRestarts int
	tunnelGuardGen uint64 // bumped on guard on/off transition; stale probe counts reset
	tunnelEpoch    uint64 // bumped per connector round and on every withdraw; late log lines from older rounds are dropped
	lastProblemLog time.Time
	healCount      int
	health         string
	coreHealthy    bool // watchdog verdict; publish gate
	guardFlags     int
	guardSleep     bool
	lastCheck      time.Time
	startedAt      time.Time
	cfgRaw         []byte
	quit           chan struct{}
	phase          int32 // lifecycle phase, atomic; see phase* consts
}

var (
	gMu sync.Mutex
	g   *engine
	// stopPending is non-nil while a previous engine's
	// background loops are still quiescing past the bounded
	// stop wait. A new start is refused until it closes, so
	// two tunnel supervisors never run over the shared
	// upstream globals. Guarded by gMu.
	stopPending chan struct{}
)

// Lifecycle phases: the single coordinator gate for
// start/stop. STARTING covers construction until the
// background loops are spawned, RUNNING is steady state,
// STOPPING begins the moment stop closes quit (every
// side-effect path checks stopping() and bails), STOPPED
// is terminal for this engine instance. Start and stop
// themselves stay serialized by gMu, so a stop issued
// during startup waits for startup to finish and then
// stops the fully-built engine -- it can never observe a
// half-built one, and nothing resurrects after it returns.
const (
	phaseStarting int32 = iota + 1
	phaseRunning
	phaseStopping
	phaseStopped
)

func (e *engine) setPhase(p int32) { atomic.StoreInt32(&e.phase, p) }
func (e *engine) getPhase() int32  { return atomic.LoadInt32(&e.phase) }

// stopping reports whether stop has begun (quit closed).
// Publish, TG, egress adoption and retry spawns check it so
// in-flight work from a stopping engine cannot write notes,
// notify, or republish after stop -- including after a
// stop->start, where the old engine must stay silent.
func (e *engine) stopping() bool {
	if e == nil {
		return true
	}
	select {
	case <-e.quit:
		return true
	default:
		return false
	}
}

// startBlockedByStop reports whether a previous engine is
// still quiescing. Caller holds gMu.
func startBlockedByStop() bool {
	if stopPending == nil {
		return false
	}
	select {
	case <-stopPending:
		stopPending = nil
		return false
	default:
		return true
	}
}

// ---------- logging / health ----------
var (
	logMu   sync.Mutex
	logRing []string
)

// ---------- panic isolation ----------
//
// One process carries every node, so a panic in any long-lived
// goroutine or handler must not take the whole deployment down.
// guarded runs fn and recovers; supervise additionally restarts
// a long-lived loop after a panic (bounded by quit). Recovered
// panics land in the console diag (redacted, never panel
// stdout beyond one neutral line) so the bug stays visible to
// the owner instead of being silently swallowed.
func guarded(name string, fn func()) { guardedOK(name, fn) }

// guardedOK is guarded reporting whether fn panicked, so
// retry wrappers can restart only on panic, never on a
// normal return (a settled one-shot loop must not re-run).
func guardedOK(name string, fn func()) (panicked bool) {
	defer func() {
		if r := recover(); r != nil {
			panicked = true
			recordDiagLine(fmt.Sprintf("recovered panic in %s: %v", name, r))
			logf("site: background task recovered")
		}
	}()
	fn()
	return false
}

// supervise restarts a long-lived loop after it returns or
// panics, with a circuit breaker: a loop that dies instantly
// every time backs off exponentially (5s to 5m) instead of
// hot-spinning and flooding the diag ring; a loop that ran
// healthily resets the breaker. A panic taken while holding
// e.mu can still wedge that mutex -- recover cannot know
// which locks were held -- so lock-holding code must stay
// panic-free; the breaker only bounds the restart churn.
func (e *engine) supervise(name string, fn func()) {
	quick := 0
	for {
		start := time.Now()
		guarded(name, fn)
		if time.Since(start) > 30*time.Second {
			quick = 0
		} else if quick < 6 {
			quick++
		}
		// First quick death still restarts in 5s; only
		// repeated instant deaths back off further.
		wait := 5 * time.Second
		if quick > 1 {
			wait = 5 * time.Second << uint(quick-1)
		}
		if wait > 5*time.Minute {
			wait = 5 * time.Minute
		}
		select {
		case <-e.quit:
			return
		case <-time.After(wait):
		}
	}
}

// spawnRetry runs one-shot-but-long-lived work (country /
// egress resolution): normal return is final, a panic
// retries with the same bounded backoff as supervise and
// then gives up loudly in the diag instead of leaving the
// gate unsettled forever after one recovered panic.
func (e *engine) spawnRetry(name string, fn func()) {
	// Tracked by e.wg like the supervised loops: stop waits
	// for country/egress work to quiesce instead of letting
	// it publish into the next engine's lifetime. Callers
	// either hold gMu (startup), lifecycleMu (apply), or are
	// themselves wg loops (watchdog), so the Add never races
	// a zero counter against stop's Wait.
	e.wg.Add(1)
	go func() {
		defer e.wg.Done()
		for attempt := 0; ; attempt++ {
			if e.stopping() {
				return
			}
			if !guardedOK(name, fn) {
				return
			}
			if attempt >= 7 {
				recordDiagLine(name + ": giving up after repeated panics")
				logf("site: background task unavailable")
				return
			}
			wait := 5 * time.Second << uint(attempt)
			if wait > 5*time.Minute {
				wait = 5 * time.Minute
			}
			select {
			case <-e.quit:
				return
			case <-time.After(wait):
			}
		}
	}()
}

// spawn is `go guarded(...)` for one-shot background work.
func spawn(name string, fn func()) { go guarded(name, fn) }

// redact scrubs anything secret-shaped out of a log/status line:
// node links, UUIDs, tunnel hostnames, the subscription path,
// key/token parameters, and literal env secrets. Applied to every
// line we print, ring-buffer, or return from Status(), including
// connector log lines (which may carry the quick-tunnel host).
var (
	uuidRe      = regexp.MustCompile(`[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{12}`)
	nodeLinkRe  = regexp.MustCompile(`(?i)\b(vless|vmess|hysteria2|hy2|trojan)://\S+`)
	protoWordRe = regexp.MustCompile(`(?i)\b(sing-cloudflared|sing-box|cloudflared|cloudflare|trycloudflare|hysteria2|hysteria|reality|vless|vmess|argo|tunnel|hy2|simple-so|connector|dashboard|registered|registration|quick|edge)\b`)
	quickURLRe  = regexp.MustCompile(`[a-z0-9-]+\.trycloudflare\.com`)
	// tunnelLocationRe accepts only the exact data-center code
	// shape (hkg01) as a whole field, so a malformed or injected
	// log line cannot plant arbitrary text in the console.
	tunnelLocationRe = regexp.MustCompile(`(?:^|\s)location=([a-z]{3}[0-9]{2})(?:\s|$)`)
	subPathRe        = regexp.MustCompile(subPrefix + `(/[A-Za-z0-9_-]+)?([^A-Za-z0-9_-]|$)`)
	consoleRe        = regexp.MustCompile(consoleBase + `(/[^\s"']*)?`)
	secretKVRe       = regexp.MustCompile(`(?i)\b(pbk|sid|k|token|password|uuid)=[^&\s"']+`)
	// Unknown multi-segment paths never enter logs verbatim:
	// they may carry owner-chosen segments. Known single-segment
	// site words survive; anything deeper collapses.
	deepPathRe = regexp.MustCompile(`(?:/[A-Za-z0-9._~-]+){2,}`)
)

// redactTunnel additionally scrubs this deployment's fixed
// tunnel domain (and current tunnel host): redact() alone
// only knows quick-tunnel hosts, so a fixed hostname in a
// connector error line reached status remote_error verbatim.
// Caller must not hold e.mu.
func (e *engine) redactTunnel(s string) string {
	if e == nil {
		return redact(s)
	}
	e.mu.Lock()
	defer e.mu.Unlock()
	return e.redactTunnelLocked(s)
}

// redactTunnelLocked is redactTunnel for callers holding e.mu
// (the tunnelErr assignments all do; cfg() would deadlock).
func (e *engine) redactTunnelLocked(s string) string {
	s = redact(s)
	hosts := []string{
		cleanHostCandidate(cfgFrom(e.saved, e.launcher, "argo_domain")),
		e.tunnelDomain, e.tunnelHost,
	}
	for _, h := range hosts {
		if len(h) >= 4 {
			s = strings.ReplaceAll(s, h, "<host>")
		}
	}
	return s
}

func redact(s string) string {
	s = nodeLinkRe.ReplaceAllString(s, "<redacted>")
	s = subPathRe.ReplaceAllString(s, "/<redacted>$2")
	s = consoleRe.ReplaceAllString(s, "/<redacted>")
	s = quickURLRe.ReplaceAllString(s, "<host>")
	s = uuidRe.ReplaceAllString(s, "<uuid>")
	s = secretKVRe.ReplaceAllString(s, "$1=<redacted>")
	s = protoWordRe.ReplaceAllString(s, "<redacted>")
	for _, key := range []string{envTunnelToken, envSubToken, envArgoAuth, envBotToken, envNotifyToken} {
		if v := strings.TrimSpace(envGet(key)); len(v) >= 8 {
			s = strings.ReplaceAll(s, v, "<redacted>")
		}
	}
	return s
}

// logSeenAt throttles repeats per message, not just consecutive
// ones: a retry loop alternating two lines must stay as quiet
// as one repeating a single line.
var logSeenAt = map[string]time.Time{}

// logf prints one plain line; the same message inside five
// minutes is suppressed so retry loops never flood the panel
// log. Distinct state changes still print immediately.
func logf(format string, args ...any) {
	msg := deepPathRe.ReplaceAllString(redact(fmt.Sprintf(format, args...)), "/<path>")
	if len(msg) > 512 {
		msg = msg[:512]
	}
	// The leading "site: " in call sites is a placeholder for
	// this deployment's log prefix variant (see features.go variant section);
	// only that line-leading prefix is swapped, "debug: " and
	// any later text pass through untouched.
	if strings.HasPrefix(msg, "site: ") {
		msg = currentLogPrefix() + ": " + strings.TrimPrefix(msg, "site: ")
	}
	now := time.Now()
	logMu.Lock()
	if at, ok := logSeenAt[msg]; ok && now.Sub(at) < 5*time.Minute {
		logMu.Unlock()
		return
	}
	if len(logSeenAt) > 256 {
		for k, at := range logSeenAt {
			if now.Sub(at) >= 5*time.Minute {
				delete(logSeenAt, k)
			}
		}
	}
	logSeenAt[msg] = now
	line := now.Format("15:04:05") + " " + msg
	logRing = append(logRing, line)
	if len(logRing) > 100 {
		logRing = logRing[len(logRing)-100:]
	}
	logMu.Unlock()
	fmt.Println(line)
}

// debugf is the opt-in full-flow trace (SIMPLE_DEBUG=1): every
// tunnel step, subscription fetch and origin arrival, so a stuck
// node can be localized to one hop. Off by default; never logs
// tokens or node links.
func debugf(format string, args ...any) {
	if envGet(envSimpleDebug) != "1" {
		return
	}
	logf("debug: "+format, args...)
}

// ---------- crash diagnostics (console only) ----------
//
// A runtime fatal/panic writes its stack to stderr; while the
// tunnel connector runs, stderr is our pipe, and unrecognised
// lines used to be dropped -- the panel showed only exit 134
// with no stack. Capture fatal-shaped lines into the console
// log ring and a capped on-disk diagnostic file (redacted,
// never panel stdout), and replay the previous run's tail into
// the console ring at startup so the owner can see why the
// last process died.
var diagMu sync.Mutex

func diagPath() string { return filepath.Join(stateDir(), "misc-diag.dat") }

func isDiagLine(line string) bool {
	return strings.HasPrefix(line, "fatal error:") ||
		strings.HasPrefix(line, "panic:") ||
		strings.HasPrefix(line, "goroutine ") ||
		strings.Contains(line, "runtime stack:") ||
		strings.HasPrefix(line, "[signal ") ||
		strings.HasPrefix(line, "*** ") ||
		strings.HasPrefix(line, "malloc") ||
		strings.HasPrefix(line, "free():") ||
		strings.HasPrefix(line, "double free") ||
		strings.Contains(line, "corrupted") ||
		strings.Contains(line, "unexpected signal") ||
		strings.HasPrefix(line, "\t") && strings.Contains(line, ".go:")
}

var diagStderrOnce sync.Once

// installDiagStderr redirects fd 2 itself into a scanned pipe.
// The 1919 capture only swapped the os.Stderr variable for the
// tunnel connector, but a Go runtime fatal and a glibc abort
// write straight to fd 2, bypassing that pipe entirely -- the
// panel showed exit 134 and the diag file stayed empty. Now
// fd 2 feeds a scanner that records fatal-shaped lines to the
// console diag (redacted, never panel stdout) and drops the
// rest, which also keeps library noise off the panel log.
// Installed once, from engineStart only (never in tests).
// readBoundedLine reads one line keeping at most limit bytes:
// a no-newline flood on stderr must not allocate unboundedly
// before truncation gets a chance to run (128MB floor). The
// remainder of an over-long line is drained and discarded.
func readBoundedLine(br *bufio.Reader, limit int) (string, error) {
	var buf []byte
	for {
		frag, err := br.ReadSlice('\n')
		if len(buf) < limit {
			n := limit - len(buf)
			if n > len(frag) {
				n = len(frag)
			}
			buf = append(buf, frag[:n]...)
		}
		if err == bufio.ErrBufferFull {
			continue
		}
		return string(buf), err
	}
}

func installDiagStderr() {
	diagStderrOnce.Do(func() {
		debug.SetTraceback("all")
		r, w, err := os.Pipe()
		if err != nil {
			return
		}
		if err := syscall.Dup3(int(w.Fd()), 2, 0); err != nil {
			_ = r.Close()
			_ = w.Close()
			return
		}
		_ = w.Close() // fd 2 holds the pipe now; the extra fd leaked
		spawn("diag-scan", func() {
			defer func() { _ = r.Close() }()
			br := bufio.NewReaderSize(r, 64*1024)
			// Flood cap: a library spewing diag-shaped lines must
			// not turn into unbounded file appends. A real fatal
			// stack fits far under the burst allowance; excess
			// lines are drained and dropped, never recorded.
			windowStart := time.Now()
			recorded := 0
			for {
				line, err := readBoundedLine(br, 64<<10)
				if trimmed := strings.TrimRight(line, "\r\n"); isDiagLine(trimmed) {
					if time.Since(windowStart) > 10*time.Second {
						windowStart, recorded = time.Now(), 0
					}
					if recorded < 3000 {
						recorded++
						recordDiagLine(trimmed)
					}
				}
				if err != nil {
					return
				}
			}
		})
	})
}

func recordDiagLine(line string) { recordDiag(line, true) }

// recordConsoleDiag keeps record-only evidence in the console
// ring without appending to the diagnostic file on every start.
func recordConsoleDiag(line string) { recordDiag(line, false) }

func recordDiag(line string, persist bool) {
	line = redact(strings.TrimRight(line, "\r\n"))
	if line == "" {
		return
	}
	if len(line) > 512 {
		line = line[:512]
	}
	stamped := time.Now().Format("15:04:05") + " diag: " + line
	logMu.Lock()
	logRing = append(logRing, stamped)
	if len(logRing) > 100 {
		logRing = logRing[len(logRing)-100:]
	}
	logMu.Unlock()
	if !persist {
		return
	}
	diagMu.Lock()
	defer diagMu.Unlock()
	path := diagPath()
	// Hard cap for every line kind: non-fatal diag lines used
	// to grow the file without bound (only fatal/panic lines
	// triggered the truncation).
	if fi, err := os.Stat(path); err == nil && fi.Size() > 512<<10 {
		_ = os.Truncate(path, 0)
	}
	f, err := os.OpenFile(path, os.O_CREATE|os.O_APPEND|os.O_WRONLY, 0o600)
	if err != nil {
		return
	}
	_, _ = f.WriteString(stamped + "\n")
	_ = f.Close()
}

// loadPrevDiag replays the tail of the diagnostic file into the
// console ring (not stdout) once at startup.
func loadPrevDiag() {
	raw, err := readFileTail(diagPath(), 64<<10)
	if err != nil || len(raw) == 0 {
		return
	}
	lines := strings.Split(strings.TrimRight(string(raw), "\n"), "\n")
	if len(lines) > 20 {
		lines = lines[len(lines)-20:]
	}
	logMu.Lock()
	for _, l := range lines {
		if l != "" {
			logRing = append(logRing, "prev "+l)
		}
	}
	if len(logRing) > 100 {
		logRing = logRing[len(logRing)-100:]
	}
	logMu.Unlock()
}

func logTail(n int) []string {
	logMu.Lock()
	defer logMu.Unlock()
	if len(logRing) <= n {
		return append([]string{}, logRing...)
	}
	return append([]string{}, logRing[len(logRing)-n:]...)
}

// envInt reads a positive env integer, clamped: an absurd
// panel value (watchdog seconds, memory MB) must not overflow
// a Duration multiplication into a busy loop or a negative
// memory limit. Callers narrow further where they need to.
func envInt(key string, def int) int {
	if v, err := strconv.Atoi(strings.TrimSpace(envGet(key))); err == nil && v > 0 {
		if v > 1<<20 {
			v = 1 << 20
		}
		return v
	}
	return def
}

// stateFileCap bounds every state/settings/scores/cache read:
// these files are kilobytes by construction, and a bloated or
// hostile copy must not be slurped whole into a 128MB process.
const stateFileCap = 1 << 20

func readFileCapped(path string, limit int64) ([]byte, error) {
	f, err := os.Open(path)
	if err != nil {
		return nil, err
	}
	defer func() { _ = f.Close() }()
	raw, err := io.ReadAll(io.LimitReader(f, limit+1))
	if err != nil {
		return nil, err
	}
	if int64(len(raw)) > limit {
		return nil, fmt.Errorf("file too large")
	}
	return raw, nil
}

// readFileTail reads at most the last limit bytes (diag replay).
func readFileTail(path string, limit int64) ([]byte, error) {
	f, err := os.Open(path)
	if err != nil {
		return nil, err
	}
	defer func() { _ = f.Close() }()
	if fi, err := f.Stat(); err == nil && fi.Size() > limit {
		if _, err := f.Seek(fi.Size()-limit, io.SeekStart); err != nil {
			return nil, err
		}
	}
	return io.ReadAll(io.LimitReader(f, limit))
}

// ---------- auto-detection: port + public host ----------
//
// Nobody should have to hand-fill PORT / NODE_HOST on a panel host:
// Pterodactyl (and its forks) already export the allocation in the
// environment. Detection order, best evidence first:
//
//	port: SERVER_PORT > P_SERVER_PORT > PORT > PROT > WEBSITES_PORT
//	      > APP_PORT > HTTP_PORT > WEB_PORT > PORT0 > ALLOCATION_PORT
//	      (first valid 1-65535 wins; none -> 8443)
//	host: NODE_HOST (manual override) > panel allocation address
//	      (SERVER_IP and friends, public IP or hostname) > egress IP
//	      looked up over HTTPS in the background with backoff retry.
//
// Only a confirmed public host is ever published: loopback/private
// candidates are skipped, never used as placeholders, and direct
// nodes stay unpublished until a public host is known. The egress
// lookup never blocks startup and never logs the address. Egress
// is a candidate, not proof of ingress (NAT panels may map a
// different address); a manual NODE_HOST / NODE_PORT still
// outranks every probe.

var portEnvKeys = []string{
	"SERVER_PORT", "P_SERVER_PORT", "PORT", "PROT", "WEBSITES_PORT",
	"APP_PORT", "HTTP_PORT", "WEB_PORT", "PORT0", "ALLOCATION_PORT",
}

var allocEnvKeys = []string{
	"SERVER_IP", "P_SERVER_IP", "ALLOCATION_IP", "PTERODACTYL_IP",
	"DOMAIN", "PUBLIC_DOMAIN", "CF_DOMAIN",
	"RAILWAY_PUBLIC_DOMAIN", "RENDER_EXTERNAL_HOSTNAME", "KOYEB_PUBLIC_DOMAIN",
	"ZEABUR_WEB_URL", "SPACE_HOST", "PUBLIC_IP", "NODE_IP",
}

func detectPort(getenv func(string) string) int {
	for _, k := range portEnvKeys {
		if p, err := strconv.Atoi(strings.TrimSpace(getenv(k))); err == nil && p >= 1 && p <= 65535 {
			return p
		}
	}
	return 8443
}

// cleanHostCandidate strips scheme/path/port decoration from an
// allocation value and validates what is left as an IP or hostname.
// Returns "" for anything implausible, so a typo falls through to
// the next candidate instead of publishing a broken node.
func cleanHostCandidate(raw string) string {
	v := strings.TrimSpace(raw)
	if idx := strings.Index(v, "://"); idx != -1 {
		v = v[idx+3:]
	}
	v = strings.SplitN(v, "/", 2)[0]
	if strings.HasPrefix(v, "[") && strings.Contains(v, "]") {
		v = v[1:strings.Index(v, "]")]
	} else if strings.Count(v, ":") == 1 {
		v = strings.SplitN(v, ":", 2)[0]
	}
	v = strings.TrimSuffix(strings.TrimSpace(v), ".")
	// Hostnames are case-insensitive; normalize once here so
	// every comparison downstream (trycloudflare suffix, SAN
	// cover, publishable suffixes, fingerprint inputs) sees
	// one spelling instead of each site folding case itself.
	// IP literals are unaffected in meaning (IPv6 hex folds).
	v = strings.ToLower(v)
	if v == "" || len(v) > 253 || v == "0.0.0.0" || v == "::" ||
		strings.EqualFold(v, "localhost") ||
		strings.ContainsAny(v, " \t\r\n\\@,;#?[]") {
		return ""
	}
	if ip := net.ParseIP(v); ip != nil {
		return v
	}
	// All-numeric dotted forms (999.999.999.999, 1.2.3.4.5,
	// 123.456) are failed IPs, not hostnames: publishing one
	// as a hostname blocked egress fallback forever because
	// it looked like a confirmed public host.
	if numericDottedHost(v) {
		return ""
	}
	for _, label := range strings.Split(v, ".") {
		if label == "" || len(label) > 63 ||
			strings.HasPrefix(label, "-") || strings.HasSuffix(label, "-") {
			return ""
		}
		for _, r := range label {
			if !(r >= 'a' && r <= 'z' || r >= 'A' && r <= 'Z' ||
				r >= '0' && r <= '9' || r == '-') {
				return ""
			}
		}
	}
	return v
}

// isTryCloudflareHost reports whether a cleaned domain is a
// temporary-tunnel hostname (or the bare trycloudflare.com,
// which is nobody's fixed domain): neither can pair with a
// fixed credential, both degrade to a quick tunnel loudly.
func isTryCloudflareHost(domain string) bool {
	return domain == "trycloudflare.com" ||
		strings.HasSuffix(domain, ".trycloudflare.com")
}

// numericDottedHost reports whether every label is all
// digits (a dotted-quad lookalike). A single numeric label
// counts too: "123456" is an inet_aton-style address, never
// a publishable hostname.
func numericDottedHost(v string) bool {
	for _, label := range strings.Split(v, ".") {
		if label == "" {
			return false
		}
		for _, r := range label {
			if r < '0' || r > '9' {
				return false
			}
		}
	}
	return true
}

func isPublicIP(ip net.IP) bool {
	if ip == nil || !ip.IsGlobalUnicast() || ip.IsPrivate() ||
		ip.IsLoopback() || ip.IsLinkLocalUnicast() || ip.IsLinkLocalMulticast() ||
		ip.IsMulticast() || ip.IsUnspecified() {
		return false
	}
	// Ranges Go's IsPrivate does not cover but which are never a
	// dialable public host: shared/CGNAT, benchmarking, reserved.
	for _, cidr := range []string{"100.64.0.0/10", "198.18.0.0/15", "240.0.0.0/4", "192.0.0.0/24"} {
		_, netw, err := net.ParseCIDR(cidr)
		if err == nil && netw.Contains(ip) {
			return false
		}
	}
	return true
}

// publishableHost is the single gate for every published direct
// address (nodes, subscription, owner file, TG, console links):
// a public IP, or an FQDN hostname that is not an internal name.
// Loopback/private/single-label candidates are never published.
func publishableHost(h string) bool {
	h = cleanHostCandidate(h)
	if h == "" {
		return false
	}
	if ip := net.ParseIP(h); ip != nil {
		return isPublicIP(ip)
	}
	lower := strings.ToLower(h)
	if !strings.Contains(lower, ".") {
		return false
	}
	for _, suf := range []string{".local", ".internal", ".intranet", ".home", ".lan", ".corp", ".localhost"} {
		if strings.HasSuffix(lower, suf) {
			return false
		}
	}
	return true
}

func validWSPath(p string) bool {
	if len(p) < 8 || p[0] != '/' {
		return false
	}
	for _, r := range p[1:] {
		if !(r >= 'a' && r <= 'z' || r >= '0' && r <= '9' || r == '-') {
			return false
		}
	}
	return true
}

// wsPath returns the persisted random route for tunnel inbound i.
func (e *engine) wsPath(i int) string {
	if e.st != nil && validWSPath(e.st.WSPaths[i]) {
		return e.st.WSPaths[i]
	}
	return []string{"/ws", "/vless-ws", "/trojan-ws"}[i]
}

// detectNodeHost returns the best publishable host known
// synchronously, its source, and whether an egress lookup is
// still needed. No publishable candidate -> ("", "", true):
// there is no placeholder host any more.
func detectNodeHost(getenv func(string) string) (host, source string, needEgress bool) {
	if v := cleanHostCandidate(getenv("NODE_HOST")); publishableHost(v) {
		return v, "manual", false
	}
	for _, k := range allocEnvKeys {
		v := cleanHostCandidate(getenv(k))
		if publishableHost(v) {
			return v, "panel", false
		}
	}
	return "", "", true
}

// egressEndpoints are assembled at runtime so the lookup hosts do
// not sit as plain literals in the string table.
func egressEndpoints(getenv func(string) string) []string {
	if raw := strings.TrimSpace(getenv("IP_LOOKUP_ENDPOINTS")); raw != "" {
		if strings.EqualFold(raw, "off") {
			return nil
		}
		var out []string
		for _, part := range strings.FieldsFunc(raw, func(r rune) bool { return r == ',' || r == ' ' }) {
			if part = strings.TrimSpace(part); part != "" {
				out = append(out, part)
			}
		}
		return out
	}
	join := func(parts ...string) string { return strings.Join(parts, "") }
	return []string{
		join("https://api.", "ipify", ".org"),
		join("https://", "icanhazip", ".com"),
		join("https://", "ifconfig", ".me/ip"),
		join("https://", "checkip.amazonaws", ".com"),
	}
}

// fetchEgressIP asks each endpoint in turn for the public egress
// address, presenting this deployment's neutral tool-style user
// agent (outboundUA), consistent with a plain HTTP client's TLS
// fingerprint.
func (e *engine) fetchEgressIP(client *http.Client, endpoints []string) string {
	for _, ep := range endpoints {
		req, err := http.NewRequest(http.MethodGet, ep, nil)
		if err != nil {
			continue
		}
		req.Header.Set("User-Agent", e.outboundUA())
		resp, err := client.Do(req)
		if err != nil {
			continue
		}
		body, _ := io.ReadAll(io.LimitReader(resp.Body, 128))
		resp.Body.Close()
		if resp.StatusCode != http.StatusOK {
			continue
		}
		if ip := net.ParseIP(strings.TrimSpace(string(body))); isPublicIP(ip) {
			return ip.String()
		}
	}
	return ""
}

// Test seams (shrunk by unit tests; production values stand).
var (
	egressBackoffs = []time.Duration{5 * time.Second, 15 * time.Second, 30 * time.Second,
		time.Minute, 2 * time.Minute, 5 * time.Minute}
	egressRecheck = time.Hour
	// egressDelayUnit scales the per-deployment startup jitter
	// (0-4 units; survival first: ready must not wait on decor) before the first egress probe, so fleets do
	// not all query the lookup endpoints in the same second
	// after boot.
	egressDelayUnit = time.Second
)

// egressStartDelay is this deployment's startup jitter, 0-4s
// derived from the variant salt: stable per deployment, spread
// across deployments.
func (e *engine) egressStartDelay() time.Duration {
	return time.Duration(e.variantInt("egress-delay", 5)) * egressDelayUnit
}

// egressOrder returns the endpoints in a per-deployment shuffled
// order, so the first-hit lookup host is not the same for every
// installation.
func (e *engine) egressOrder(endpoints []string) []string {
	out := append([]string{}, endpoints...)
	h := e.variantHash("egress-order")
	for i := len(out) - 1; i > 0; i-- {
		j := int(h[i%len(h)]) % (i + 1)
		out[i], out[j] = out[j], out[i]
	}
	return out
}

// cachedEgress returns the persisted egress address when it is
// still fresh (under a day old), for instant reuse at startup
// while the background recheck runs.
func (e *engine) cachedEgress() (string, bool) {
	if e == nil || e.st == nil || e.st.EgressAt <= 0 {
		return "", false
	}
	ip := net.ParseIP(e.st.EgressCache)
	if !isPublicIP(ip) {
		return "", false
	}
	age := time.Since(time.Unix(e.st.EgressAt, 0))
	if age < -24*time.Hour || age >= 24*time.Hour {
		return "", false
	}
	return ip.String(), true
}

// egressStale reports whether this probe generation has been
// superseded (settings apply) or a confirmed manual/panel host
// has won; either way the probe must stop without touching the
// published host.
func (e *engine) egressStale(gen int) bool {
	e.mu.Lock()
	defer e.mu.Unlock()
	return e.stopping() || gen != e.hostGen || e.hostSource == "manual" || e.hostSource == "panel"
}

// waitEgress sleeps for d, waking early on shutdown, and reports
// whether the probe is still current afterwards.
func (e *engine) waitEgress(gen int, d time.Duration) bool {
	if d > 0 {
		select {
		case <-e.quit:
			return false
		case <-time.After(d):
		}
	}
	return !e.egressStale(gen)
}

// adoptEgress publishes ip as the egress host when the probe is
// still current. Reports (changed, adopted).
func (e *engine) adoptEgress(gen int, ip string) (bool, bool) {
	e.mu.Lock()
	defer e.mu.Unlock()
	if e.stopping() || gen != e.hostGen || e.hostSource == "manual" || e.hostSource == "panel" {
		return false, false
	}
	changed := e.nodeHost != ip
	e.nodeHost, e.hostSource = ip, "egress"
	return changed, true
}

// resolveEgress fills in the public host in the background when
// neither a manual host nor a public allocation was available
// (startEngine only launches it then; a manual host set meanwhile
// bumps the generation and stops the loop). A fresh cached
// address from the state file is republished immediately, then
// rechecked in the background; the first probe waits out a
// per-deployment startup jitter so boots do not burst-query the
// lookup endpoints in lockstep. It retries with backoff until it
// lands (failure only ever means "not ready yet", never a
// placeholder publication), then re-checks hourly while the host
// source stays egress. The address itself is never logged.
func (e *engine) resolveEgress(gen int) {
	endpoints := e.egressOrder(egressEndpoints(envGet))
	if len(endpoints) == 0 || e.egressStale(gen) {
		return
	}
	if ip, fresh := e.cachedEgress(); fresh {
		if changed, ok := e.adoptEgress(gen, ip); ok && changed {
			e.publishNodes()
		}
	}
	if !e.waitEgress(gen, e.egressStartDelay()) {
		return
	}
	client := &http.Client{Timeout: 3 * time.Second}
	round := 0
	for {
		ip := e.fetchEgressIP(client, endpoints)
		if ip != "" {
			changed, ok := e.adoptEgress(gen, ip)
			if !ok {
				return
			}
			// Refresh the cross-restart cache (address only
			// ever lands in the encoded state file, never
			// in a log line).
			if e.st != nil {
				e.st.EgressCache, e.st.EgressAt = ip, time.Now().Unix()
				e.persistState()
			}
			if changed {
				e.publishNodes()
			}
			round = 0
			if egressRecheck <= 0 {
				return
			}
			if !e.waitEgress(gen, egressRecheck) {
				return
			}
			continue
		}
		wait := egressBackoffs[len(egressBackoffs)-1]
		if round < len(egressBackoffs) {
			wait = egressBackoffs[round]
		}
		round++
		// Small jitter so fleets do not retry in lockstep.
		wait += time.Duration(time.Now().UnixNano() % int64(time.Second))
		if !e.waitEgress(gen, wait) {
			return
		}
	}
}

func portFree(port int) bool {
	ln, err := net.Listen("tcp", fmt.Sprintf("127.0.0.1:%d", port))
	if err != nil {
		return false
	}
	_ = ln.Close()
	// The origin also binds [::1] when IPv6 loopback exists;
	// a port whose v6 side is taken by something else would
	// send localhost-first dialers to the wrong process, so
	// it counts as occupied. IPv6 simply being unavailable
	// does not: the origin degrades to v4-only there.
	ln6, err := net.Listen("tcp", fmt.Sprintf("[::1]:%d", port))
	if err != nil {
		return !strings.Contains(err.Error(), "address already in use")
	}
	_ = ln6.Close()
	return true
}

func freePort() int {
	ln, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		return 18080
	}
	defer ln.Close()
	return ln.Addr().(*net.TCPAddr).Port
}

// WebSocket early data is ON by default (king's clients run
// ed=2560; console/env can turn it off). The node path and the
// inbound transport must agree exactly: node "?ed=N" pairs with
// inbound max_early_data=N + early_data_header_name, and either
// both are present or neither is. Half-open (node carries ed,
// inbound header only) let the client stuff the first bytes into
// the Sec-WebSocket-Protocol subprotocol header, which the
// preferred-front + edge + http2 tunnel layers may strip or
// reject, killing the handshake while registration looks healthy.
// EARLY_DATA=0 (panel env) or the console switch opts out of
// the fully paired form; node and inbound always move together.
const earlyDataMax = 2560

// vmessTransport builds a WS inbound transport, paired with the
// published node path by construction: both read the same engine
// field, decided once at startup, so the two sides never drift.
func vmessTransport(on bool, path string) map[string]any {
	tr := map[string]any{"type": "ws", "path": path}
	if on {
		tr["max_early_data"] = earlyDataMax
		tr["early_data_header_name"] = "Sec-WebSocket-Protocol"
	}
	return tr
}

func startEngine() error {
	scrubSensitiveEnv()
	raiseFDLimit()
	gMu.Lock()
	defer gMu.Unlock()
	if g != nil {
		return nil
	}
	if startBlockedByStop() {
		return fmt.Errorf("previous instance still stopping")
	}
	guardFlags, guardVeto := assessGuard(collectGuardInput())
	if guardVeto {
		return startGuardCover(guardFlags)
	}
	saved := loadSettingsFile(prefsFileName)
	launcher := loadSettingsFile(launcherFileName)
	probe := &engine{saved: saved, launcher: launcher}
	sni := probe.effective().SNI
	st, err := loadState(sni)
	if err != nil {
		return err
	}
	port := detectPort(envGet)
	// ARGO_PORT is the tunnel origin mux: console, subscription,
	// homepage and the three WS protocol paths all land here, so
	// the fixed-token dashboard origin stays http://127.0.0.1:8001
	// by default exactly like the template.
	argoCfg := probe.argoPortCfg()
	argo := argoCfg
	if argo == port || !portFree(argo) {
		argo = freePort()
		for argo == port {
			argo = freePort()
		}
		defer logf("site: local port adjusted")
	}
	nodeHost, hostSource, needEgress := detectNodeHost(envGet)
	if v := probe.cfg("node_host"); v != "" {
		// Saved/launcher hand-filled host wins only if publishable;
		// a loopback/private value is ignored (console shows why)
		// and detection/egress carries on instead.
		if h := cleanHostCandidate(v); publishableHost(h) {
			nodeHost, hostSource, needEgress = h, "manual", false
		}
	}
	e := &engine{
		st: st, port: port, nodeHost: nodeHost, hostSource: hostSource,
		vmessPort: argo, argoCfgPort: argoCfg,
		saved: saved, launcher: launcher,
		health: "starting", coreHealthy: true, startedAt: time.Now(),
		quit: make(chan struct{}), tunnelRestart: make(chan uint64, 1),
	}
	e.setPhase(phaseStarting)
	e.refreshMemBudget()
	raiseUDPBuffers(e.memLimit())
	e.guardFlags = guardFlags
	loadPrevDiag()
	envNearMissDiag(envSnapKeys())
	if e.memNote != "" {
		recordConsoleDiag("memory limit unreadable, conservative budget in use")
		logf("site: memory limit unknown, using conservative budget")
	}
	if guardFlags != 0 {
		// Record-only by construction here: veto returned
		// above, and low-spec/virtualization never veto.
		recordConsoleDiag(fmt.Sprintf("env flags=%d", guardFlags))
	}
	e.connGov = newConnGovernor()
	e.earlyData = e.earlyDataOn()
	e.publishPort = port
	if n, err := strconv.Atoi(e.cfg("node_port")); err == nil && n >= 1 && n <= 65535 {
		e.publishPort = n
	}
	e.cfgRaw = e.buildBoxConfig()
	if err := e.startBox(); err != nil {
		return err
	}
	if err := e.startHTTP(); err != nil {
		e.mu.Lock()
		box := e.box
		e.mu.Unlock()
		if box != nil {
			_ = box.Close()
		}
		return err
	}
	if err := e.startFront(); err != nil {
		e.mu.Lock()
		box, srv := e.box, e.httpSrv
		e.mu.Unlock()
		if srv != nil {
			_ = srv.Close()
		}
		if box != nil {
			_ = box.Close()
		}
		return err
	}
	g = e
	logf("site: listening on %d", e.port)
	e.mu.Lock()
	e.countryDone = make(chan struct{})
	e.countryDeadline = time.Now().Add(countryWaitBound)
	e.mu.Unlock()
	e.spawnRetry("country", e.resolveCountry)
	e.publishNodes()
	// Egress probing only runs when no publishable host is
	// confirmed yet: a manual NODE_HOST / saved host or a public
	// panel allocation sets needEgress=false in detectNodeHost
	// (and the saved-host override above), so a confirmed host
	// never triggers lookup traffic.
	if needEgress {
		e.spawnRetry("egress", func() { e.resolveEgress(0) })
	}
	e.wg.Add(4)
	go func() { defer e.wg.Done(); e.supervise("watchdog", e.watchdog) }()
	go func() { defer e.wg.Done(); e.supervise("remote-supervisor", e.tunnelSupervisor) }()
	go func() { defer e.wg.Done(); e.supervise("remote-probe", e.tunnelProbeLoop) }()
	go func() { defer e.wg.Done(); e.supervise("cron", e.cronLoop) }()
	e.setPhase(phaseRunning)
	return nil
}

// buildBoxConfig renders the sing-box config from current
// settings: REALITY + HY2 direct, VMess/VLESS/Trojan WS inbounds
// on loopback behind the ARGO_PORT mux. WS inbounds carry no tls
// block (TLS terminates at the edge; origin is plain WS).
func (e *engine) buildBoxConfig() []byte {
	st := e.st
	// One typed snapshot for every setting this config needs:
	// sni/dns/hy2 can no longer be read half-old/half-new
	// across a concurrent save, and sni is cleaned here
	// exactly as in node links and the certificate (the raw
	// cfg value previously leaked into the REALITY inbound
	// when it arrived decorated via env/launcher).
	eff := e.effective()
	sni := eff.SNI
	e.mu.Lock()
	earlyData := e.earlyData
	e.mu.Unlock()
	dnsCfg := map[string]any{
		"servers": []map[string]any{{"type": "local", "tag": "local"}},
		"final":   "local", "strategy": "prefer_ipv4",
	}
	if ds := eff.DNS; ds != "" && !eff.DNSSystem {
		dnsCfg = map[string]any{
			"servers": []map[string]any{{"type": "udp", "tag": "local", "server": ds}},
			"final":   "local", "strategy": "prefer_ipv4",
		}
	}
	hy2 := map[string]any{
		"tag": "hy2", "type": "hysteria2",
		"listen": "::", "listen_port": e.port,
		"users": []map[string]any{{"password": st.UUID}},
		"tls": map[string]any{
			"enabled": true, "alpn": []string{"h3"},
			"certificate": []string{st.CertPEM},
			"key":         []string{st.KeyPEM},
		},
	}
	// hy2_up/hy2_down are CLIENT-perspective (console matches
	// NekoBox: up = client upload, down = client download).
	// The server inbound speaks server-perspective, so the
	// directions cross here and only here: server up carries
	// client download, server down carries client upload.
	clientUp, clientDown := eff.HY2ClientUp, eff.HY2ClientDown
	if clientUp > 0 || clientDown > 0 {
		if clientDown > 0 {
			hy2["up_mbps"] = clientDown
		}
		if clientUp > 0 {
			hy2["down_mbps"] = clientUp
		}
	} else {
		hy2["ignore_client_bandwidth"] = true
	}
	// Masquerade answers unauthenticated HTTP/3 probes with
	// this deployment's ordinary plain 404 (static string
	// form): the same face an unknown TCP path gets. Never
	// proxy to the origin mux -- it carries subscription,
	// console and WS routes, and its /healthz trusts loopback
	// callers, which a masquerade proxy would forge.
	hy2["masquerade"] = map[string]any{
		"type":        "string",
		"status_code": 404,
		"headers": map[string][]string{
			"Cache-Control":          {"no-store"},
			"Content-Type":           {"text/html; charset=utf-8"},
			"X-Content-Type-Options": {"nosniff"},
		},
		"content": e.notFoundPage(false),
	}
	if eff.HY2Obfs != "" {
		hy2["obfs"] = map[string]any{"type": "salamander", "password": eff.HY2Obfs}
	}
	// BBR profile follows the perf tier (only bites when HY2
	// bandwidth is off / BBR congestion control; Brutal
	// fixed-rate ignores it). Auto/balanced keep the upstream
	// standard default by omitting the field.
	switch eff.PerfMode {
	case "eco":
		hy2["bbr_profile"] = "conservative"
	case "full":
		hy2["bbr_profile"] = "aggressive"
	}
	wsTr := func(path string) map[string]any { return vmessTransport(earlyData, path) }
	cfg := map[string]any{
		"log": map[string]any{"disabled": true},
		"dns": dnsCfg,
		"inbounds": []map[string]any{
			{
				// No listen address: the front door injects TLS
				// connections straight into this inbound (see
				// wrapWSInbound), so it opens no socket at all --
				// no loopback listener for a local probe to find,
				// and the inbound sees the real client source.
				"tag": "reality", "type": "vless",
				"users": []map[string]any{{"uuid": st.UUID, "flow": "xtls-rprx-vision"}},
				"tls": map[string]any{
					"enabled": true, "server_name": sni,
					"reality": map[string]any{
						"enabled":   true,
						"handshake": map[string]any{"server": sni, "server_port": 443},
						// Replay window: captured ClientHellos
						// older than this are refused. 5m keeps
						// the anti-replay value without
						// rejecting real clients on drifted
						// panel/phone clocks. (Field sits on
						// the reality object, not handshake:
						// upstream option schema, verified by
						// prepareBox in tests.)
						"max_time_difference": "5m",
						"private_key":         st.PrivateKey,
						"short_id":            []string{st.ShortID},
					},
				},
			},
			hy2,
			{
				// No listen address: the site mux upgrades the
				// websocket itself and injects the connection
				// (see wsInbound), so these inbounds open no
				// loopback listener of their own.
				"tag": "vmess-ws", "type": "vmess",
				"users":     []map[string]any{{"uuid": st.UUID, "alterId": 0}},
				"transport": wsTr(e.wsPath(0)),
			},
			{
				"tag": "vless-ws", "type": "vless",
				"users":     []map[string]any{{"uuid": st.UUID}},
				"transport": wsTr(e.wsPath(1)),
			},
			{
				"tag": "trojan-ws", "type": "trojan",
				"users":     []map[string]any{{"password": st.UUID}},
				"transport": wsTr(e.wsPath(2)),
			},
		},
		"outbounds": []map[string]any{{"type": "direct", "tag": "direct"}},
		"route":     map[string]any{"final": "direct", "default_domain_resolver": "local"},
	}
	raw, _ := json.Marshal(cfg)
	return raw
}

// prepareBox parses and constructs a box without starting it.
// Verified against sing-box v1.14.4 source: box.New builds the
// managers/inbounds and validates TLS/config, but listeners
// only bind in Start (inbound Start stage). So a rebuild can
// construct the replacement first and keep the old box serving
// if construction fails, instead of closing the old box and
// discovering the new config is broken afterwards.
func prepareBox(cfgRaw []byte) (*box.Box, error) {
	ctx := buildContext(context.Background())
	opts, err := sjson.UnmarshalExtendedContext[option.Options](ctx, cfgRaw)
	if err != nil {
		return nil, fmt.Errorf("config: %w", err)
	}
	inst, err := box.New(box.Options{Context: ctx, Options: opts})
	if err != nil {
		return nil, fmt.Errorf("core: %w", err)
	}
	return inst, nil
}

func (e *engine) startBox() error {
	e.mu.Lock()
	cfgRaw := e.cfgRaw
	e.mu.Unlock()
	inst, err := prepareBox(cfgRaw)
	if err != nil {
		// Heal closed the old box before calling here, so a
		// failed rebuild must not leave e.box pointing at the
		// closed instance (rebuildCore already nils it).
		e.mu.Lock()
		e.box = nil
		e.mu.Unlock()
		return err
	}
	if err := inst.Start(); err != nil {
		_ = inst.Close()
		e.mu.Lock()
		e.box = nil
		e.mu.Unlock()
		return fmt.Errorf("start: %w", err)
	}
	e.mu.Lock()
	e.box = inst
	e.mu.Unlock()
	return nil
}

// subPrefix is the owner-chosen subscription path, assembled at
// runtime so the literal does not appear in the .so string table.
var subPrefix = strings.Join([]string{"/zhk", "arc"}, "")

// subPath is the legacy subscription route: the bare path plus a
// persisted 128-bit random token segment, kept working for URLs
// imported before the bare path became the primary route. The old
// /sub and every other unknown path return a byte-identical 404.
func (e *engine) subPath() string { return subPrefix + "/" + e.subToken() }

// notFound is the one and only plain 404: same status, headers
// and body bytes for unknown paths, bare WS paths,
// unauthenticated console/API paths, wrong passwords and method
// mismatches. Only the console-base copy (notFoundDoor, an
// intentional owner design) carries the script-built login form
// (heading click creates it, posting to <current-path>/login);
// everywhere else that post returns this same plain page. The
// plain page carries no form, script or form-control styling:
// nothing in its bytes hints a form exists anywhere.
// The error pages are per-deployment variants: title and heading
// wording, colour scheme, font stack, column width, alignment,
// paragraph order and button text all derive from the variant
// salt, so a random-path 404 does not name the family in one
// request, while every 404 within a deployment stays
// byte-identical (no door differential). The 400 page shares the
// style pools so the two look like one ordinary site. No brand
// word appears on either page; the home link is generic.

// errorStyle is the shared cosmetic pick for both error pages.
type errorStyle struct {
	bg, fg, accent, border, inputBg string
	font, width, align, home        string
	order                           int
}

func (e *engine) errorStyle() errorStyle {
	schemes := []struct{ bg, fg, accent, border, inputBg string }{
		{"#050914", "#edf6ff", "#75dcff", "#2b4066", "#0d1d35"},
		{"#0a1730", "#e8eef7", "#8fd0ff", "#2b4066", "#16233a"},
		{"#0e1420", "#e8eef7", "#8fd0ff", "#2b4066", "#16233a"},
		{"#0b1220", "#dbeafe", "#7dd3fc", "#1e3a5f", "#111c2e"},
		{"#101827", "#e2e8f0", "#93c5fd", "#334155", "#1e293b"},
		{"#0d1526", "#e0f2fe", "#38bdf8", "#1e40af", "#172554"},
	}
	sc := schemes[e.variantInt("err-scheme", len(schemes))]
	return errorStyle{
		bg: sc.bg, fg: sc.fg, accent: sc.accent, border: sc.border, inputBg: sc.inputBg,
		font: e.variantPick("err-font", []string{
			"system-ui,sans-serif",
			"-apple-system,'Segoe UI',Roboto,sans-serif",
			"'Helvetica Neue',Arial,sans-serif",
			"Georgia,'Times New Roman',serif",
			"Verdana,Geneva,sans-serif",
			"'Trebuchet MS',Tahoma,sans-serif",
		}),
		width: e.variantPick("err-width", []string{"560px", "640px", "700px", "760px", "820px"}),
		align: e.variantPick("err-align", []string{"left", "left", "center"}),
		home: e.variantPick("err-home", []string{
			"Back to home", "Return to the homepage", "Go to the front page",
			"Home", "Back to start", "Return home",
		}),
		order: e.variantInt("err-order", 3),
	}
}

// css is the one static stylesheet for every error page. It
// deliberately carries no form-control rules: the plain 404 and
// 400 have no form, so input/button styling there would be a
// residual hint of a form that is not on the page. The console
// door's script styles its own controls inline when it builds
// them, so the door page's static face stays identical to the
// plain 404's.
func (st errorStyle) css() string {
	return "body{font-family:" + st.font + ";background:" + st.bg +
		";color:" + st.fg + ";max-width:" + st.width +
		";margin:0 auto;padding:20px;line-height:1.5;text-align:" + st.align + "}" +
		"a{color:" + st.accent + "}"
}

// errorBody assembles heading/intro/home-link in the deployment's
// paragraph order. headingHTML is already-rendered markup.
func (st errorStyle) errorBody(headingHTML, intro string) string {
	home := `<p><a href="/">` + st.home + `</a></p>`
	para := ""
	if intro != "" {
		para = "<p>" + intro + "</p>"
	}
	switch st.order {
	case 1:
		return headingHTML + home + para
	case 2:
		if para == "" {
			return headingHTML + home
		}
		return headingHTML + para
	default:
		return headingHTML + para + home
	}
}

// notFoundPage renders this deployment's 404. The static markup
// carries no form element at all: the login form is built by
// script when the heading is clicked (posting to
// <current-path>/login), so the served bytes show an ordinary
// error page and only the console base answers the post.
func (e *engine) notFoundPage(door bool) string {
	st := e.errorStyle()
	title := e.variantPick("404-title", []string{
		"Not found", "Page not found", "404 Not Found", "Not Found",
		"404", "Page Not Found", "404 - Not Found",
	})
	heading := e.variantPick("404-heading", []string{
		"404 — page not found", "Page not found", "404 Not Found",
		"This page could not be found", "Not found", "404 — Not Found",
		"The page you requested was not found", "Oops, page not found",
	})
	intro := e.variantPick("404-intro", []string{
		"The page you are looking for does not exist or has been moved.",
		"Sorry, we could not find that page.",
		"The requested URL was not found on this server.",
		"It may have been removed, renamed, or is temporarily unavailable.",
		"The link may be broken, or the page may have been removed.",
		"",
	})
	button := e.variantPick("404-button", []string{
		"Sign in", "Log in", "Continue", "Submit", "Enter",
	})
	titleID := e.variantPick("404-title-id", []string{"t", "title", "h", "heading", "ttl"})
	formID := e.variantPick("404-form-id", []string{"f", "login", "signin", "auth", "gate"})
	placeholder := ""
	if e.variantInt("404-placeholder", 2) == 0 {
		placeholder = "Password"
	}
	// Script skeleton variants: trigger event, binding style,
	// variable names, action construction and append target all
	// vary per deployment, so the door script is not one fixed
	// skeleton across installations. Function is unchanged:
	// heading interaction builds the form posting to
	// <current-path>/login, and every 404 stays byte-identical
	// within the deployment.
	fv := e.variantPick("404-fvar", []string{"f", "fm", "form", "el", "box"})
	iv := e.variantPick("404-ivar", []string{"i", "pw", "inp", "field", "p"})
	bv := e.variantPick("404-bvar", []string{"b", "btn", "go", "sb", "ok"})
	act := e.variantPick("404-action", []string{
		`location.pathname.replace(/\/$/,"")+"/login"`,
		`location.pathname.replace(/\/+$/,"")+"/login"`,
		`(location.pathname.endsWith("/")?location.pathname.slice(0,-1):location.pathname)+"/login"`,
		`location.pathname.split("/").filter(Boolean).join("/").replace(/^/,"/")+"/login"`,
	})
	appendTo := e.variantPick("404-append", []string{
		"document.body",
		`document.getElementById("` + titleID + `").parentNode.parentNode`,
		"document.querySelector('main')||document.body",
	})
	ph := ""
	if placeholder != "" {
		ph = iv + `.placeholder="` + placeholder + `";`
	}
	ac := ""
	if e.variantInt("404-autocomplete", 2) == 0 {
		ac = iv + `.autocomplete="current-password";`
	}
	// The door form's controls are styled inline by the script
	// itself (same palette as the page), never by the static
	// stylesheet: the served style block stays byte-identical
	// to the plain 404's, with no form-control rules in it.
	ctl := "font:inherit;padding:8px 12px;border-radius:8px;border:1px solid " +
		st.border + ";background:" + st.inputBg + ";color:" + st.fg
	body := `if(document.getElementById("` + formID + `"))return;` +
		`var ` + fv + `=document.createElement("form");` + fv + `.id="` + formID + `";` + fv + `.method="post";` +
		fv + `.action=` + act + `;` + fv + `.style.marginTop="18px";` +
		`var ` + iv + `=document.createElement("input");` + iv + `.name="password";` + iv + `.type="password";` +
		ac + iv + `.setAttribute("aria-label","Password");` + ph +
		iv + `.style.cssText="` + ctl + `";` +
		`var ` + bv + `=document.createElement("button");` + bv + `.textContent="` + button + `";` +
		bv + `.style.cssText="` + ctl + `;cursor:pointer";` +
		fv + `.appendChild(` + iv + `);` + fv + `.appendChild(document.createTextNode(" "));` + fv + `.appendChild(` + bv + `);` +
		appendTo + `.appendChild(` + fv + `);` + iv + `.focus()`
	// The trigger is always a plain click: a dblclick variant
	// made roughly a quarter of deployments look like the door
	// was broken on a single click. Other skeleton variants
	// (binding style, names, action form) still vary.
	ev := "click"
	var script string
	switch e.variantInt("404-bind", 3) {
	case 1:
		script = `<script>document.getElementById("` + titleID + `").addEventListener("` + ev + `",function(){` + body + `});</script>`
	case 2:
		script = `<script>var h=document.getElementById("` + titleID + `");h["on` + ev + `"]=function(){` + body + `};</script>`
	default:
		script = `<script>document.getElementById("` + titleID + `").on` + ev + `=function(){` + body + `};</script>`
	}
	// Only the console-base 404 carries the login script; every
	// other path gets a plain 404 with no door signature.
	if !door {
		plain := `<!doctype html><html lang="en"><head><meta charset="utf-8">` +
			`<meta name="viewport" content="width=device-width,initial-scale=1">` +
			`<title>` + title + `</title><style>` + st.css() + `</style></head>` +
			`<body>` + st.errorBody("<h1>"+heading+"</h1>", intro) + `</body></html>`
		// Same-shape face: pad the plain 404 to the door page's
		// exact byte length with collapsed footer whitespace, so
		// a size probe cannot tell the console base from any
		// other unknown path. Headers already match (write404).
		if pad := len(e.notFoundPage(true)) - len(plain); pad > 17 {
			plain = strings.Replace(plain, "</body>",
				"<footer>"+strings.Repeat(" ", pad-17)+"</footer></body>", 1)
		}
		return plain
	}
	headingHTML := `<h1><a id="` + titleID + `" style="color:inherit;text-decoration:none">` + heading + `</a></h1>`
	return `<!doctype html><html lang="en"><head><meta charset="utf-8">` +
		`<meta name="viewport" content="width=device-width,initial-scale=1">` +
		`<title>` + title + `</title><style>` + st.css() + `</style></head>` +
		`<body>` + st.errorBody(headingHTML, intro) + script + `</body></html>`
}

// badRequestPage renders this deployment's 400 in the same style
// pools as the 404, so garbage bytes and a missing Host get an
// ordinary-looking site error, not a family signature.
func (e *engine) badRequestPage() string {
	st := e.errorStyle()
	title := e.variantPick("400-title", []string{
		"Bad request", "400 Bad Request", "Bad Request", "400",
		"400 - Bad Request",
	})
	heading := e.variantPick("400-heading", []string{
		"400 — bad request", "Bad request", "400 Bad Request",
		"Bad Request", "400 — Bad Request",
	})
	intro := e.variantPick("400-intro", []string{
		"Your browser sent a request that this server could not understand.",
		"The request could not be understood by the server.",
		"Sorry, that request was not valid.",
		"",
	})
	return `<!doctype html><html lang="en"><head><meta charset="utf-8">` +
		`<meta name="viewport" content="width=device-width,initial-scale=1">` +
		`<title>` + title + `</title><style>` + st.css() + `</style></head>` +
		`<body>` + st.errorBody("<h1>"+heading+"</h1>", intro) + `</body></html>`
}

// Default (stateless) renders, kept under the old names for
// callers/tests without an engine at hand. A real deployment's
// pages come from its own salt via the methods above; a
// stateless engine renders exactly these bytes.
var (
	notFoundPage   = (&engine{}).notFoundPage(false)
	badRequestPage = (&engine{}).badRequestPage()
)

func (e *engine) notFound(w http.ResponseWriter) { e.write404(w, false) }

func (e *engine) write404(w http.ResponseWriter, door bool) {
	page := e.notFoundPage(door)
	// Same header face on every 404, signed in or not: no
	// preset header from an earlier handler stage may leak
	// into it and become a session-validity oracle.
	w.Header().Del("Cache-Control")
	w.Header().Set("Cache-Control", "no-store")
	w.Header().Set("Content-Type", "text/html; charset=utf-8")
	w.Header().Set("Content-Length", strconv.Itoa(len(page)))
	w.WriteHeader(http.StatusNotFound)
	_, _ = io.WriteString(w, page)
}

// notFoundDoor serves the console-base 404: the only 404 that
// carries the login script. Every other path gets the plain 404.
func (e *engine) notFoundDoor(w http.ResponseWriter) { e.write404(w, true) }

// badRequestResponse is the raw 400 answer for bytes that never
// reach the HTTP server (front-door garbage, missing Host,
// oversized head). Its header face is the site's own 404 face
// (write404 through the handler): same header set, same wire
// order -- Cache-Control: no-store first, then Content-Length,
// Content-Type and X-Content-Type-Options, then the automatic
// Date, then Connection: close -- so a malformed probe and an
// unknown path present one consistent site face instead of two
// distinguishable implementations.
func (e *engine) badRequestResponse() string {
	body := e.badRequestPage()
	return fmt.Sprintf("HTTP/1.1 400 Bad Request\r\n"+
		"Cache-Control: no-store\r\n"+
		"Content-Length: %d\r\n"+
		"Content-Type: text/html; charset=utf-8\r\n"+
		"X-Content-Type-Options: nosniff\r\n"+
		"Date: %s\r\n"+
		"Connection: close\r\n\r\n%s",
		len(body), time.Now().UTC().Format(http.TimeFormat), body)
}

// hasTunnelHeaders reports whether the request arrived through
// the tunnel edge (which stamps Cf-* headers) rather than from a
// direct loopback caller such as the watchdog.
func hasTunnelHeaders(r *http.Request) bool {
	for name := range r.Header {
		if strings.HasPrefix(strings.ToLower(name), "cf-") {
			return true
		}
	}
	return false
}

// handler is the public front door (main port); originHandler is
// the loopback origin the tunnel connector dials. They share one
// mux except /healthz: on the main port it is always the plain
// 404, with or without tunnel headers, so no probe can tell the
// path exists; only a direct loopback GET/HEAD on the origin
// (the watchdog) gets the health reply.
// validWSUpgrade reports whether r is a well-formed websocket
// upgrade (the shape a real WS client sends). Anything else
// carrying an Upgrade header is a failed upgrade: it gets the
// ordinary 404 face and the connection closes, exactly like an
// ordinary request that asked for Connection: close, instead of
// hanging open on keepalive as a differential tell.
// wsUpgradeShape is the one websocket-upgrade predicate for
// both the peek layer (raw head) and the handler (parsed
// request). It matches the ws library's own acceptance rules
// exactly (key length 24, version 13, HTTP/1.1+, exact
// Connection token): anything looser lets a malformed upgrade
// reach the library, which answers with its own bare 500/426
// and confirms the WS path without credentials.
func wsUpgradeShape(method, proto, upgrade, connection, key, version string) bool {
	if method != http.MethodGet || proto != "HTTP/1.1" ||
		!strings.EqualFold(upgrade, "websocket") ||
		len(key) != 24 || version != "13" {
		return false
	}
	for _, t := range strings.Split(connection, ",") {
		if strings.EqualFold(strings.TrimSpace(t), "upgrade") {
			return true
		}
	}
	return false
}

func validWSUpgrade(r *http.Request) bool {
	// The ws library reads only the FIRST Connection header:
	// joining every value here judged "Connection: keep-alive"
	// + "Connection: Upgrade" valid, the library then hijacked
	// and answered its own bare 400, and the returned conn was
	// dropped -- a library error face plus a leaked fd/slot.
	// Judge exactly what the library judges: the first value.
	conn := ""
	if vals := r.Header.Values("Connection"); len(vals) > 0 {
		conn = vals[0]
	}
	return wsUpgradeShape(r.Method, r.Proto, r.Header.Get("Upgrade"),
		conn,
		r.Header.Get("Sec-WebSocket-Key"), r.Header.Get("Sec-WebSocket-Version"))
}

// trackingWriter records whether a response has started, so
// the panic guard never appends a 404 to a started or hijacked
// answer. Hijack/Flush/Unwrap delegate so websocket upgrades,
// streaming flushes and ResponseController deadlines keep
// working through the wrapper.
type trackingWriter struct {
	http.ResponseWriter
	wrote bool
}

func (t *trackingWriter) WriteHeader(code int) {
	t.wrote = true
	t.ResponseWriter.WriteHeader(code)
}

func (t *trackingWriter) Write(b []byte) (int, error) {
	t.wrote = true
	return t.ResponseWriter.Write(b)
}

func (t *trackingWriter) Flush() {
	t.wrote = true
	if f, ok := t.ResponseWriter.(http.Flusher); ok {
		f.Flush()
	}
}

func (t *trackingWriter) Hijack() (net.Conn, *bufio.ReadWriter, error) {
	hj, ok := t.ResponseWriter.(http.Hijacker)
	if !ok {
		return nil, nil, fmt.Errorf("hijack unsupported")
	}
	conn, rw, err := hj.Hijack()
	if err == nil {
		t.wrote = true
	}
	return conn, rw, err
}

func (t *trackingWriter) Unwrap() http.ResponseWriter { return t.ResponseWriter }

func (e *engine) handler() http.Handler { return e.handlerOn(false) }

func (e *engine) originHandler() http.Handler { return e.handlerOn(true) }

func (e *engine) handlerOn(origin bool) http.Handler {
	// One mux for front door and tunnel origin alike: game site,
	// image preview, subscription, console, and the three WS
	// protocol paths proxied to their loopback inbounds. Route
	// order is collision priority: subscription and console are
	// matched before the public game paths, and everything else
	// is the same byte-identical 404.
	wsTags := map[string]string{
		e.wsPath(0): "vmess-ws", e.wsPath(1): "vless-ws", e.wsPath(2): "trojan-ws",
	}
	serveSub := func(w http.ResponseWriter, r *http.Request) {
		e.waitCountry(r)
		b := e.bundle()
		links := b.links
		if len(links) == 0 {
			// Nothing publishable yet (direct host unconfirmed and
			// tunnel unregistered): say so instead of handing a
			// client an empty/placeholder subscription to import.
			w.Header().Set("Content-Type", "text/plain")
			w.Header().Set("Cache-Control", "no-store")
			w.Header().Set("Retry-After", "30")
			w.WriteHeader(http.StatusServiceUnavailable)
			_, _ = io.WriteString(w, "not ready\n")
			return
		}
		w.Header().Set("Cache-Control", "no-store")
		w.Header().Set("Referrer-Policy", "no-referrer")
		w.Header().Set("X-Robots-Tag", "noindex")
		if r.URL.Query().Get("format") == "clash" {
			// Clash/Mihomo YAML: the import path that actually
			// carries HY2 up/down into NekoBox (its hysteria2://
			// link parser ignores bandwidth params upstream).
			w.Header().Set("Content-Type", "text/yaml; charset=utf-8")
			_, _ = io.WriteString(w, e.clashOf(b))
			return
		}
		w.Header().Set("Content-Type", "text/plain")
		_, _ = io.WriteString(w, subscriptionFrom(links))
	}
	inner := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		isWS := wsTags[r.URL.Path] != "" && validWSUpgrade(r)
		// The watchdog's loopback health probe never queues
		// behind the origin semaphore: a tunnel HTTP flood
		// filling every slot must not read as a dead origin
		// and trigger a self-heal restart. Only the exact
		// direct-loopback, tunnel-header-free probe shape
		// (the same gate the healthz route itself applies).
		probeHost, _, _ := net.SplitHostPort(r.RemoteAddr)
		isProbe := origin && r.URL.Path == "/healthz" &&
			net.ParseIP(probeHost) != nil && net.ParseIP(probeHost).IsLoopback() &&
			!hasTunnelHeaders(r)
		if origin && !isWS && !isProbe {
			e.mu.Lock()
			budget := e.httpSem
			e.mu.Unlock()
			if budget == nil {
				// Wiring safety net: refresh creates the budget
				// (fail-closed nil acquire stays as the guard).
				e.refreshHTTPBudget()
				e.mu.Lock()
				budget = e.httpSem
				e.mu.Unlock()
			}
			{
				if !budget.tryAcquire() {
					w.Header().Set("Content-Type", "text/plain")
					w.Header().Set("Cache-Control", "no-store")
					w.Header().Set("Retry-After", "30")
					w.WriteHeader(http.StatusServiceUnavailable)
					_, _ = io.WriteString(w, "busy\n")
					return
				}
				defer budget.release()
			}
		}
		if !isWS {
			// Body-read and response-write bounds for ordinary
			// requests (WS upgrades are long-lived by design).
			rc := http.NewResponseController(w)
			readDl, writeDl := 30*time.Second, 90*time.Second
			if r.Method == http.MethodPost && strings.Contains(r.URL.Path, "/api/") && r.URL.Query().Get("op") == "upload" {
				// Console upload cap is 64MB; a slow tunnel or
				// phone uplink needs minutes, not 30s.
				readDl, writeDl = 10*time.Minute, 11*time.Minute
			}
			_ = rc.SetReadDeadline(time.Now().Add(readDl))
			_ = rc.SetWriteDeadline(time.Now().Add(writeDl))
		}
		// Tag which face the request arrived on (direct front
		// door vs tunnel origin) so asset tags can be
		// domain-separated per face downstream.
		r = withFace(r, origin)
		w.Header().Set("X-Content-Type-Options", "nosniff")
		if r.RequestURI == "*" {
			// Asterisk-form (OPTIONS *): same face as any
			// unknown path, never a stock server reply.
			e.notFound(w)
			return
		}
		path := r.URL.Path
		if r.Header.Get("Upgrade") != "" && !r.Close &&
			!(wsTags[path] != "" && validWSUpgrade(r)) {
			// Failed upgrade (unknown path, or a WS path with a
			// malformed upgrade): answer and close, the same
			// face an ordinary Connection: close request gets.
			// First requests on a connection are rewritten by
			// the peek layer so the server itself emits the
			// close header in canonical position (r.Close is
			// already set then); this covers later keepalive
			// requests. A valid upgrade on a real WS path is
			// untouched.
			w.Header().Set("Connection", "close")
		}
		sub := e.subPrefixCfg()
		cp := consoleBase
		get := r.Method == http.MethodGet || r.Method == http.MethodHead
		if e.guardSleep && !guardPublicRoute(path, r.Method) {
			// Silent sleep: every non-public path, including
			// the console base and subscription, is the
			// ordinary plain 404. Normal starts are untouched.
			e.notFound(w)
			return
		}
		switch {
		case path == "/" && get:
			e.serveHome(w, r)
		case path == "/preview" && r.Method == http.MethodPost:
			e.servePreview(w, r)
		case path == sub && get:
			serveSub(w, r)
		case strings.HasPrefix(path, sub+"/") && get &&
			subtle.ConstantTimeCompare([]byte(path), []byte(sub+"/"+e.subToken())) == 1:
			serveSub(w, r)
		case wsTags[path] != "":
			if !validWSUpgrade(r) {
				// Same face as every unknown path. A bare probe
				// (no Upgrade header) keeps keepalive as usual;
				// a failed upgrade closes, per the preset above.
				e.notFound(w)
				return
			}
			in := wsInboundByTag(wsTags[path])
			if in == nil {
				if !r.Close {
					w.Header().Set("Connection", "close")
				}
				e.notFound(w)
				return
			}
			// Direct front-door connections already hold a
			// slot from frontConn; only tunnel-origin upgrades
			// take one here (counting direct WS twice halved
			// its capacity and broke max_conn=1 outright).
			var releaseWS func()
			if origin {
				wsKey := clientConnKey(r)
				if wsKey == "loop" {
					// A loopback WS session is a real session,
					// not the watchdog probe: count it in the
					// ordinary pool so it cannot eat the
					// loopback reserve the probe relies on.
					wsKey = "peer:127.0.0.1"
				}
				if !e.acquireConnKey(wsKey) {
					// Same face as the unregistered-inbound
					// branch: a distinct busy reply would
					// confirm the WS path under saturation.
					if !r.Close {
						w.Header().Set("Connection", "close")
					}
					e.notFound(w)
					return
				}
				// The slot is held for the session's life and
				// returned by the inbound's onClose, not when
				// serveWS returns (that is the handshake, not
				// the session: releasing there made the cap
				// count handshakes, not connections).
				var once sync.Once
				releaseWS = func() {
					once.Do(func() { e.releaseConnKey(wsKey, false) })
				}
			}
			func() {
				defer func() {
					if rec := recover(); rec != nil {
						if releaseWS != nil {
							releaseWS()
						}
						panic(rec)
					}
				}()
				in.serveWS(w, r, e, releaseWS)
			}()
		case path == "/healthz":
			remoteHost, _, _ := net.SplitHostPort(r.RemoteAddr)
			if !origin || !get ||
				net.ParseIP(remoteHost) == nil || !net.ParseIP(remoteHost).IsLoopback() ||
				hasTunnelHeaders(r) {
				e.notFound(w)
				return
			}
			// ok means the site is serving, exactly as on the
			// public face: a degraded remote link does not make
			// the homepage down, so it must not flip ok either.
			// Field names match /api/status (uptime_s).
			raw, _ := json.Marshal(map[string]any{
				"ok":       true,
				"uptime_s": e.uptimeSec(),
			})
			w.Header().Set("Content-Type", "application/json")
			w.Header().Set("Content-Length", strconv.Itoa(len(raw)))
			_, _ = w.Write(raw)
		case path == cp && get:
			// Console base: signed-in browsers get the console;
			// everyone else gets the ordinary fake 404 whose
			// heading is the only door. No naked login page.
			if !validSession(r) {
				e.notFoundDoor(w)
				return
			}
			e.serveConsole(w, r, cp)
		case path == cp+"/login" && r.Method == http.MethodPost:
			e.serveLogin(w, r, cp)
		case strings.HasPrefix(path, cp+"/api/"):
			if !validSession(r) {
				e.notFound(w)
				return
			}
			e.serveConsole(w, r, cp)
		case get && path == "/favicon.ico":
			e.serveFavicon(w, r)
		case get && path == "/robots.txt":
			serveRobots(w, r)
		case get && path == "/leaderboard":
			e.serveLeaderboardPage(w, r)
		case get && path == "/spectate":
			e.serveSpectate(w, r)
		case get && path == "/image-preview":
			e.servePreviewPage(w, r)
		case get && path == "/about":
			e.serveAbout(w, r)
		case get && path == "/assets/arena.css":
			e.serveAsset(w, r, "text/css; charset=utf-8", arenaCSS)
		case get && path == "/assets/arena.js":
			e.serveAsset(w, r, "text/javascript; charset=utf-8", arenaJS)
		case get && path == "/api/status":
			e.serveGameStatus(w, r)
		case get && path == "/api/leaderboard":
			e.serveGameLeaderboard(w, r)
		case path == "/api/join" && r.Method == http.MethodPost:
			e.serveJoin(w, r)
		case path == "/api/score" && r.Method == http.MethodPost:
			e.serveScore(w, r)
		default:
			e.notFound(w)
		}
	})
	// A handler panic answers the ordinary 404 face instead of
	// killing the single process -- but only when nothing was
	// written yet. Appending a 404 after a started (or
	// hijacked) response corrupts a good answer and leaks that
	// something went wrong mid-stream; then just stop.
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		tw := &trackingWriter{ResponseWriter: w}
		defer func() {
			if rec := recover(); rec != nil {
				recordDiagLine(fmt.Sprintf("recovered panic in handler: %v", rec))
				if !tw.wrote {
					guarded("handler-404", func() { e.notFound(tw) })
				}
			}
		}()
		inner.ServeHTTP(tw, r)
	})
}

// serveLogin is the internal login post behind the fake-404
// heading. Wrong password, throttled attempts and every other
// failure answer the same byte-identical 404.
func (e *engine) serveLogin(w http.ResponseWriter, r *http.Request, cp string) {
	specs := loginSpecs(r)
	if !beginLoginSpecs(specs) {
		e.notFound(w)
		return
	}
	// The reserved attempt is judged exactly once, even if
	// form parsing or the password lookup panics: an unjudged
	// reservation wedges the bucket at its threshold forever.
	judged := false
	defer func() {
		if !judged {
			finishLoginSpecs(specs, false)
		}
	}()
	r.Body = http.MaxBytesReader(w, r.Body, 16<<10)
	_ = r.ParseForm()
	// PostForm only: a password in the query string would land
	// in logs and browser history. Compare hashes so length
	// does not leak through the constant-time compare.
	given := sha256.Sum256([]byte(r.PostFormValue("password")))
	want := sha256.Sum256([]byte(e.consolePassword()))
	if subtle.ConstantTimeCompare(given[:], want[:]) != 1 {
		// No artificial delay: a fixed failure sleep would make
		// this endpoint distinguishable from an unknown path by
		// timing alone. The reserved-attempt budget is the
		// throttle; failure, lockout and unknown path all answer
		// the same 404 at the same speed.
		finishLoginSpecs(specs, false)
		judged = true
		e.notFound(w)
		return
	}
	finishLoginSpecs(specs, true)
	judged = true
	http.SetCookie(w, &http.Cookie{
		Name: sessionCookieName, Value: newSession(), Path: cp,
		MaxAge: 30 * 24 * 3600, HttpOnly: true, SameSite: http.SameSiteLaxMode,
		Secure: secureRequest(r),
	})
	http.Redirect(w, r, cp, http.StatusSeeOther)
}

// tryLockLifecycle waits briefly for the lifecycle lock: a
// fast apply (the common case) lets a follow-up save proceed,
// a long rebuild refuses instead of queueing a save the client
// will time out on and walk away from.
func (e *engine) tryLockLifecycle(ctx context.Context, wait time.Duration) bool {
	deadline := time.Now().Add(wait)
	for {
		if e.lifecycleMu.TryLock() {
			return true
		}
		if ctx.Err() != nil || time.Now().After(deadline) {
			return false
		}
		time.Sleep(10 * time.Millisecond)
	}
}

func (e *engine) serveConsole(w http.ResponseWriter, r *http.Request, cp string) {
	path := r.URL.Path
	if path == cp && r.Method == http.MethodGet {
		w.Header().Set("Content-Type", "text/html; charset=utf-8")
		w.Header().Set("Cache-Control", "no-store")
		w.Header().Set("Referrer-Policy", "no-referrer")
		w.Header().Set("X-Robots-Tag", "noindex")
		w.Header().Set("X-Frame-Options", "DENY")
		_, _ = io.WriteString(w, e.consolePage())
		return
	}
	w.Header().Set("Content-Type", "application/json")
	w.Header().Set("Cache-Control", "no-store")
	enc := json.NewEncoder(w)
	if r.Method == http.MethodPost {
		// CSRF depth: SameSite=Lax has a short post-login
		// window in Chrome; reject cross-site browser posts.
		if site := r.Header.Get("Sec-Fetch-Site"); site == "cross-site" {
			_ = enc.Encode(map[string]string{"error": "来源不对，已拒绝"})
			return
		}
		if origin := r.Header.Get("Origin"); origin != "" {
			if u, err := url.Parse(origin); err != nil || u.Host != r.Host {
				_ = enc.Encode(map[string]string{"error": "来源不对，已拒绝"})
				return
			}
		}
	}
	switch {
	case path == cp+consoleAPIState && r.Method == http.MethodGet:
		_ = enc.Encode(e.consoleState())
	case path == cp+consoleAPISave && r.Method == http.MethodPost:
		var body map[string]string
		if err := json.NewDecoder(io.LimitReader(r.Body, 64<<10)).Decode(&body); err != nil {
			_ = enc.Encode(map[string]string{"error": "请求格式不对"})
			return
		}
		// One save/apply/rebuild at a time. A second save does
		// NOT queue behind a running apply: queueing meant the
		// client timed out, walked away, and the save executed
		// anyway minutes later. Refuse fast and let the owner
		// retry; nothing is persisted for a refused save.
		if !e.tryLockLifecycle(r.Context(), 3*time.Second) {
			_ = enc.Encode(map[string]string{"error": "上一笔保存正在生效，请稍等几秒再保存"})
			return
		}
		defer e.lifecycleMu.Unlock()
		savedTxMu.Lock()
		defer savedTxMu.Unlock()
		if r.Context().Err() != nil {
			return // client already gone: do not execute
		}
		e.mu.Lock()
		old := e.saved
		next := old
		e.mu.Unlock()
		// Only fields actually present in the body change; a
		// partial submit must not clear everything else.
		setBool := func(dst **bool, key string) {
			if v, ok := body[key]; ok {
				*dst = parseBoolSel(v)
			}
		}
		setStr := func(dst *string, key string) {
			if v, ok := body[key]; ok {
				*dst = strings.TrimSpace(v)
			}
		}
		setBool(&next.TunnelEnable, "tunnel_enable")
		setBool(&next.TGEnable, "tg_enable")
		setBool(&next.EarlyData, "early_data")
		setBool(&next.TunnelProbe, "tunnel_probe")
		if v, ok := body["tunnel_protocol"]; ok {
			next.TunnelProtocol = strings.ToLower(strings.TrimSpace(v))
		}
		setStr(&next.ArgoPort, "argo_port")
		setStr(&next.ArgoDomain, "argo_domain")
		setStr(&next.NodeHost, "node_host")
		setStr(&next.NodePort, "node_port")
		setStr(&next.Preferred, "preferred")
		setStr(&next.SubPath, "sub_path")
		if len(next.SubPath) > 1 {
			// Canonical form has no trailing slash: "/foo//"
			// used to survive as "/foo/" and mint double-slash
			// token links. A lone "/" stays and is rejected
			// by validateSettings instead of clearing silently.
			next.SubPath = strings.TrimRight(next.SubPath, "/")
		}
		setStr(&next.ChatID, "chat_id")
		setStr(&next.Prefix, "prefix")
		setStr(&next.HY2Up, "hy2_up")
		setStr(&next.HY2Down, "hy2_down")
		setStr(&next.SNI, "sni")
		setStr(&next.FP, "fp")
		setStr(&next.DNS, "dns")
		setStr(&next.MaxConn, "max_conn")
		setStr(&next.MemLimitMB, "mem_limit_mb")
		if _, ok := body["mem_limit_mb"]; ok {
			if next.MemLimitMB != "" {
				next.MemLimitCleared = false
			} else if old.MemLimitMB != "" {
				next.MemLimitCleared = true
			}
		}
		if v, ok := body["perf_mode"]; ok {
			// Canonicalize spellings (incl. Chinese labels);
			// an unrecognized value survives verbatim so
			// validateSettings rejects it loudly.
			if n := normalizePerfMode(v); n == "auto" {
				next.PerfMode = ""
				if old.PerfMode != "" {
					next.PerfCleared = true
				}
			} else if n != "" {
				next.PerfMode, next.PerfCleared = n, false
			} else {
				next.PerfMode = strings.TrimSpace(v)
			}
		}
		// Normalize host-shaped fields so a pasted URL/port/path
		// cannot be published or written into the tunnel config
		// verbatim. A non-empty value that does not clean to a
		// host at all is an owner typo: reject it loudly
		// instead of silently saving the cleared/default form
		// (the old flow turned "bad domain!" into "" and the
		// save reported success with the field emptied).
		for _, hf := range []struct {
			key, name string
			dst       *string
		}{{"argo_domain", "固定隧道域名", &next.ArgoDomain},
			{"node_host", "直连地址", &next.NodeHost},
			{"sni", "SNI", &next.SNI}} {
			// Only fields in this submit are judged: an old
			// bad saved value must not lock unrelated saves.
			if _, present := body[hf.key]; present && *hf.dst != "" {
				cleaned := cleanHostCandidate(*hf.dst)
				if cleaned == "" {
					_ = enc.Encode(map[string]string{"error": hf.name + "格式不对，未保存"})
					return
				}
				*hf.dst = cleaned
			}
		}
		if next.Preferred != "" {
			// Preferred may carry a :port; normalize through
			// its own parser, never cleanHostCandidate (which
			// would strip the port). Invalid values survive
			// to validateSettings and are rejected there.
			next.Preferred = normalizePreferredList(next.Preferred)
		}
		// Clearing a hand prefix returns to the detected
		// country; the tombstone stops launcher/env resurrecting it.
		if _, ok := body["prefix"]; ok {
			if next.Prefix != "" {
				next.PrefixCleared = false
			} else if old.Prefix != "" {
				next.PrefixCleared = true
			}
		}
		// Clearing a saved DNS/HY2 value returns to the built-in
		// default; the tombstone stops launcher/env resurrecting
		// underneath (only on an actual clear transition, so an
		// unrelated save never tombstones an env-only setup).
		if _, ok := body["dns"]; ok {
			if next.DNS != "" {
				next.DNSCleared = false
			} else if old.DNS != "" {
				next.DNSCleared = true
			}
		}
		if _, ok := body["hy2_up"]; ok {
			if next.HY2Up != "" {
				next.HY2UpCleared = false
			} else if old.HY2Up != "" {
				next.HY2UpCleared = true
			}
		}
		if _, ok := body["hy2_down"]; ok {
			if next.HY2Down != "" {
				next.HY2DownCleared = false
			} else if old.HY2Down != "" {
				next.HY2DownCleared = true
			}
		}
		// Secret fields: blank = keep, "-" = clear (tombstoned so
		// launcher/env values do not resurrect).
		if v, ok := body["argo_auth"]; ok {
			v = strings.TrimSpace(v)
			if v == "-" {
				next.ArgoAuth, next.ArgoAuthCleared = "", true
			} else if v != "" {
				next.ArgoAuth, next.ArgoAuthCleared = v, false
			}
		}
		if v, ok := body["hy2_obfs"]; ok {
			v = strings.TrimSpace(v)
			if v == "-" {
				next.HY2Obfs, next.HY2ObfsCleared = "", true
			} else if v != "" {
				next.HY2Obfs, next.HY2ObfsCleared = v, false
			}
		}
		passChanged := false
		if v, ok := body["console_pass"]; ok {
			if v == "-" {
				// "-" clears the saved password, falling back to the
				// launcher value or the built-in default.
				passChanged = next.ConsolePass != ""
				next.ConsolePass = ""
			} else if v != "" {
				if _, src := e.consolePasswordSource(); src == "env" {
					_ = enc.Encode(map[string]string{"error": "环境变量 " + envAdminPass + " 覆盖中，改密不生效，先撤环境变量"})
					return
				}
				if v == adminDefaultPassword {
					_ = enc.Encode(map[string]string{"error": "新密码不能和默认密码相同"})
					return
				}
				if len(v) < 8 {
					_ = enc.Encode(map[string]string{"error": "新密码至少 8 位"})
					return
				}
				passChanged = next.ConsolePass != v
				next.ConsolePass = v
			}
		}
		botTok, hasBotTok := body["bot_token"]
		botTok = strings.TrimSpace(botTok)
		chatID, hasChatID := body["chat_id"]
		if hasBotTok && hasChatID && botTok == "-" && chatID == "-" {
			next.BotToken, next.ChatID, next.TGCleared = "", "", true
		} else {
			if hasBotTok {
				if botTok == "-" {
					next.BotToken = ""
				} else if botTok != "" {
					next.BotToken, next.TGCleared = botTok, false
				}
			}
			if hasChatID {
				if chatID == "-" {
					next.ChatID = ""
				} else if chatID != "" {
					next.ChatID, next.TGCleared = strings.TrimSpace(chatID), false
				}
			}
		}
		if msg := validateSettings(next, old, e); msg != "" {
			_ = enc.Encode(map[string]string{"error": msg})
			return
		}
		if err := savePrefs(next); err != nil {
			_ = enc.Encode(map[string]string{"error": "保存落盘失败，配置未改动"})
			return
		}
		e.mu.Lock()
		e.saved = next
		e.mu.Unlock()
		if passChanged {
			// A password change kicks every other session; the
			// current one stays signed in.
			if tok, ok := sessionToken(r); ok {
				dropOtherSessions(tok)
			}
		}
		// Respond first, apply in background: no 502/404/bounce.
		// The response is honest about the two phases (saved,
		// applying) and carries the apply sequence the console
		// polls for the real outcome, including rollback.
		e.mu.Lock()
		e.applySeq++
		seq := e.applySeq
		e.applyStatus, e.applyMsg = "applying", ""
		e.mu.Unlock()
		_ = enc.Encode(map[string]any{"ok": "已保存，正在生效", "apply_seq": seq})
		spawn("settings-apply", func() { e.applySettings(old, next, seq) })
	case path == cp+consoleAPIRestart && r.Method == http.MethodPost:
		// Owner-requested full restart: answer first, then exit
		// the whole host process so the panel relaunches it
		// (fresh pull, fresh registry, fresh everything). The
		// console is already authenticated at this point; the
		// UI double-click confirm is the only guard, by owner
		// request. Non-zero exit reads as a crash to panels
		// that only auto-restart on abnormal exit.
		_ = enc.Encode(map[string]string{"ok": "正在重启，稍等半分钟刷新"})
		if f, ok := w.(http.Flusher); ok {
			f.Flush()
		}
		spawn("owner-restart", func() {
			time.Sleep(800 * time.Millisecond)
			shutdownBrowser()
			logf("site: restarting at owner request")
			processExit(1)
		})
	case path == cp+consoleAPIRefresh && r.Method == http.MethodPost:
		if why := e.restartTunnelManual(); why != "" {
			_ = enc.Encode(map[string]string{"error": why})
		} else {
			_ = enc.Encode(map[string]string{"ok": "隧道重启中，稍后刷新状态看注册节点"})
		}
	case path == cp+consoleAPIChatID && r.Method == http.MethodPost:
		id, err := e.tgFetchChatID()
		if err != nil {
			_ = enc.Encode(map[string]string{"error": "获取失败：" + err.Error()})
			return
		}
		_ = enc.Encode(map[string]string{"chat_id": id})
	case path == cp+consoleAPITGTest && r.Method == http.MethodPost:
		if !e.tgEnabled() {
			_ = enc.Encode(map[string]string{"error": "TG 通知开关是关的"})
			return
		}
		// Force bypasses debounce/fingerprint, never the ready
		// gate: an unready test send would ship placeholder data.
		if queued, why := e.tgNotifyReady(true); !queued {
			_ = enc.Encode(map[string]string{"error": why})
			return
		}
		_ = enc.Encode(map[string]string{"ok": "测试通知已排发"})
	default:
		if !e.serveConsoleTools(w, r, cp, enc) {
			e.notFound(w)
		}
	}
}

// readHeaderTimeout bounds how long a connection may take to
// deliver its request head, identically at every layer that
// peeks at the first bytes (front-door classifier, Host peek)
// and in the HTTP servers themselves, so a half-sent token
// hangs no longer here than on an ordinary web server.
const readHeaderTimeout = 10 * time.Second

// currentArgoPort is the actual loopback origin port right now
// (startup may have adjusted it away from the configured value;
// a settings rebuild only moves it on an explicit change).
func (e *engine) currentArgoPort() int {
	e.mu.Lock()
	defer e.mu.Unlock()
	return e.vmessPort
}

// listenLoopback binds the tunnel origin on both loopback
// families, same port: dashboard defaults point the fixed
// tunnel origin at http://localhost:<port>, and localhost may
// resolve to ::1 first, so both spellings must reach the mux
// without the owner hand-editing the origin to 127.0.0.1.
// Loopback only either way, nothing is exposed externally.
// The v4 bind is mandatory (existing behaviour: failure is a
// startup error); a v6 bind failure (no IPv6, ::1 taken)
// degrades to v4-only instead of failing the start.
func listenLoopback(port int) (net.Listener, error) {
	ln4, err := net.Listen("tcp", fmt.Sprintf("127.0.0.1:%d", port))
	if err != nil {
		return nil, err
	}
	ln6, err := net.Listen("tcp", fmt.Sprintf("[::1]:%d", port))
	if err != nil {
		debugf("local v6 loopback unavailable, v4 only")
		return ln4, nil
	}
	return newMultiListener(ln4, ln6), nil
}

// multiListener merges several listeners into one so a single
// http.Server.Serve owns the whole origin lifecycle: Close
// (rebuild port move, watchdog heal, Stop) tears down every
// family at once, and Serve is never called twice on the
// same Server. If one family dies permanently the other
// keeps serving; Accept only fails once all are gone.
type multiListener struct {
	lns   []net.Listener
	queue *chanListener
	mu    sync.Mutex
	alive int
}

func newMultiListener(lns ...net.Listener) *multiListener {
	m := &multiListener{lns: lns, queue: newChanListener(lns[0].Addr(), 16), alive: len(lns)}
	for _, ln := range lns {
		spawn("origin-accept", func() { m.acceptLoop(ln) })
	}
	return m
}

func (m *multiListener) acceptLoop(ln net.Listener) {
	for {
		conn, err := ln.Accept()
		if err != nil {
			if m.queue.isClosed() {
				return
			}
			if ne, ok := err.(net.Error); ok && ne.Temporary() {
				time.Sleep(50 * time.Millisecond)
				continue
			}
			m.mu.Lock()
			m.alive--
			last := m.alive == 0
			m.mu.Unlock()
			if last {
				_ = m.Close()
			}
			return
		}
		if !m.queue.offer(conn) {
			_ = conn.Close()
			return
		}
	}
}

func (m *multiListener) Accept() (net.Conn, error) {
	return m.queue.Accept()
}

func (m *multiListener) Close() error {
	// Idempotent via the queue; closing it also drains and
	// closes queued connections and wakes blocked producers.
	err := m.queue.Close()
	for _, ln := range m.lns {
		_ = ln.Close()
	}
	return err
}

func (m *multiListener) Addr() net.Addr { return m.lns[0].Addr() }

func (e *engine) startHTTP() error {
	srv := &http.Server{Addr: fmt.Sprintf("127.0.0.1:%d", e.currentArgoPort()), Handler: e.originHandler(), ReadHeaderTimeout: readHeaderTimeout, IdleTimeout: 60 * time.Second, MaxHeaderBytes: 64 << 10}
	ln, err := listenLoopback(e.currentArgoPort())
	if err != nil {
		logf("site: local port unavailable, retrying")
		return err
	}
	e.mu.Lock()
	e.httpSrv = srv
	e.mu.Unlock()
	spawn("origin-serve", func() { _ = srv.Serve(hostPeekListener{ln, e}) })
	return nil
}

// ---------- front door: one TCP port, web + REALITY ----------
//
// The panel port is shared: plain HTTP (browser homepage and the
// subscription path) is served by the same mux as the tunnel
// origin, everything else (TLS ClientHello) is relayed untouched
// into the REALITY inbound in-process. Published node port unchanged.

type prefixConn struct {
	net.Conn
	r io.Reader
}

func (c *prefixConn) Read(p []byte) (int, error) { return c.r.Read(p) }

// chanListener is a bounded in-process listener queue. The
// channel form had three races: two concurrent Close calls
// could both pass the done check and double-close (panic);
// a producer selecting between "enqueue" and "done" could
// enqueue after Close had drained, leaking the connection
// and its governor slot forever; and Accept could return a
// queued connection after Close. A mutex queue with a
// broadcast notify channel makes close idempotent and every
// hand-off atomic with the closed flag.
type chanListener struct {
	mu     sync.Mutex
	queue  []net.Conn
	cap    int
	closed bool
	notify chan struct{} // closed+replaced on every state change
	addr   net.Addr
}

func newChanListener(addr net.Addr, capacity int) *chanListener {
	return &chanListener{cap: capacity, notify: make(chan struct{}), addr: addr}
}

func (l *chanListener) broadcastLocked() {
	close(l.notify)
	l.notify = make(chan struct{})
}

func (l *chanListener) Accept() (net.Conn, error) {
	for {
		l.mu.Lock()
		if len(l.queue) > 0 && !l.closed {
			c := l.queue[0]
			l.queue = l.queue[1:]
			l.broadcastLocked()
			l.mu.Unlock()
			return c, nil
		}
		if l.closed {
			l.mu.Unlock()
			return nil, net.ErrClosed
		}
		wait := l.notify
		l.mu.Unlock()
		<-wait
	}
}

// offer queues c, blocking while the queue is full. It
// reports false when the listener is (or becomes) closed, in
// which case the caller still owns c and must close it.
func (l *chanListener) offer(c net.Conn) bool {
	for {
		l.mu.Lock()
		if l.closed {
			l.mu.Unlock()
			return false
		}
		if len(l.queue) < l.cap {
			l.queue = append(l.queue, c)
			l.broadcastLocked()
			l.mu.Unlock()
			return true
		}
		wait := l.notify
		l.mu.Unlock()
		<-wait
	}
}

func (l *chanListener) Close() error {
	l.mu.Lock()
	if l.closed {
		l.mu.Unlock()
		return nil
	}
	l.closed = true
	queued := l.queue
	l.queue = nil
	l.broadcastLocked()
	l.mu.Unlock()
	// Drain queued-but-unaccepted connections: each holds a
	// front-door slot that only its Close returns.
	for _, c := range queued {
		_ = c.Close()
	}
	return nil
}
func (l *chanListener) Addr() net.Addr { return l.addr }

func (l *chanListener) isClosed() bool {
	l.mu.Lock()
	defer l.mu.Unlock()
	return l.closed
}

// Front-door classification. The port carries plain HTTP (the
// site) and TLS (the direct node) side by side, so the first
// bytes decide. Classification reads until the decision is
// certain instead of trusting one Read: a request line split
// across TCP segments ("G" then "ET / ...") must land on the
// web server exactly like an unsplit one, and every method
// token (TRACE, CONNECT, custom verbs) is HTTP, not just the
// common seven. A TLS record is decided on its first byte so
// the handshake is never held up waiting for more. Anything
// else is neither and gets the site's plain 400, the same
// answer an ordinary web server gives garbage bytes, instead
// of being forwarded into the TLS inbound where its fallback
// behaviour would be a tell.
type frontKind int

const (
	frontNeedMore frontKind = iota
	frontHTTP
	frontTLS
	frontOther
)

func classifyFront(b []byte) frontKind {
	if len(b) == 0 {
		return frontNeedMore
	}
	if b[0] == 0x16 { // TLS handshake record
		return frontTLS
	}
	// Method token per RFC 7230 tchar, the same set Go's own
	// HTTP parser accepts: one-char and dotted methods are
	// HTTP here exactly as they are to the web server behind
	// us, so the boundary is the parser's, not a private one.
	// The length cap only bounds the undecided read.
	for i, c := range b {
		if c == ' ' {
			if i >= 1 {
				return frontHTTP
			}
			return frontOther
		}
		if !isTokenChar(c) {
			return frontOther
		}
		if i >= 64 {
			return frontOther
		}
	}
	return frontNeedMore
}

// isTokenChar reports RFC 7230 tchar membership.
func isTokenChar(c byte) bool {
	switch c {
	case '!', '#', '$', '%', '&', '\'', '*', '+', '-', '.', '^', '_', '`', '|', '~':
		return true
	}
	return c >= 'A' && c <= 'Z' || c >= 'a' && c <= 'z' || c >= '0' && c <= '9'
}

func (e *engine) startFront() error {
	cl := newChanListener(&net.TCPAddr{Port: e.port}, 16)
	web := &http.Server{Handler: e.handler(), ReadHeaderTimeout: readHeaderTimeout, IdleTimeout: 60 * time.Second, MaxHeaderBytes: 64 << 10}
	e.mu.Lock()
	oldSrv, oldCL := e.frontSrv, e.frontCL
	e.frontSrv, e.frontCL = web, cl
	e.frontLn = nil
	e.mu.Unlock()
	if oldSrv != nil {
		_ = oldSrv.Close()
	}
	if oldCL != nil {
		_ = oldCL.Close()
	}
	spawn("front-serve", func() { _ = web.Serve(hostPeekListener{cl, e}) })
	return nil
}

// connGovernor is the single connection budget: total cap
// (read live from max_conn, so a console save takes effect
// without restart), a per-source-prefix cap so one source
// cannot take every slot, an HTTP sub-pool so web keepalives
// cannot starve the proxy classes, and a small loopback
// reserve so the watchdog probe never queues behind a flood
// and misreads a full house as a dead front door (which used
// to self-heal-restart the whole core under load).
type connGovernor struct {
	mu    sync.Mutex
	total int
	http  int
	loop  int
	per   map[string]int
}

func newConnGovernor() *connGovernor { return &connGovernor{per: map[string]int{}} }

// connPrefixKey buckets a client address for caps and login
// limits: IPv4 exact, IPv6 by /64 (address rotation inside a
// delegated prefix must not mint fresh budgets), loopback as
// one trusted local bucket.
func connPrefixKey(ip net.IP) string {
	if ip == nil {
		return "peer:unknown"
	}
	if ip.IsLoopback() {
		return "loop"
	}
	if v4 := ip.To4(); v4 != nil {
		return "peer:" + v4.String()
	}
	return "peer:" + ip.Mask(net.CIDRMask(64, 128)).String() + "/64"
}

func connKeyOf(remote string) string {
	host, _, err := net.SplitHostPort(remote)
	if err != nil {
		host = remote
	}
	return connPrefixKey(net.ParseIP(host))
}

// clientConnKey keys a request by its real client prefix,
// trusting the CDN client-IP header only from the loopback
// tunnel connector (same rule as loginKey/clientAddrKey).
func clientConnKey(r *http.Request) string {
	host, _, err := net.SplitHostPort(r.RemoteAddr)
	if err != nil {
		host = r.RemoteAddr
	}
	ip := net.ParseIP(host)
	if cf := trustedClientIP(r); cf != nil {
		return connPrefixKey(cf)
	}
	return connPrefixKey(ip)
}

func (e *engine) acquireConnKey(key string) bool {
	g := e.connGov
	if g == nil {
		return true
	}
	limit := e.maxConn()
	// Per-source ceiling. NAT'd households and unmuxed clients
	// easily exceed double digits; MAX_CONN_PER_IP overrides.
	// Still capped at half the total below, so small tiers
	// keep their old bound.
	perCeil := 256
	if e.perfMode() == "full" {
		perCeil = 512
	}
	perOverride := envInt("MAX_CONN_PER_IP", 0)
	// Registered before the lock so it runs after unlock:
	// refusal logging must not happen under g.mu, and a
	// silent refusal reads as a dead node to the owner.
	var refused string
	defer func() {
		if refused != "" {
			logf("site: %s", refused)
		}
	}()
	g.mu.Lock()
	defer g.mu.Unlock()
	if key == "loop" {
		if g.loop >= 8 {
			return false
		}
		g.loop++
		return true
	}
	perCap := limit / 2
	if perCap < 16 {
		perCap = 16
	}
	if perCap > perCeil {
		perCap = perCeil
	}
	if perOverride > 0 {
		perCap = perOverride
	}
	if limit < perCap {
		perCap = limit
	}
	if g.total >= limit {
		refused = "connection limit reached"
		return false
	}
	if g.per[key] >= perCap {
		refused = "per-source connection limit reached"
		return false
	}
	g.total++
	g.per[key]++
	return true
}

// markConnHTTP moves an already-counted front-door connection
// into the HTTP sub-pool; false means the sub-pool is full and
// the caller closes the connection (releasing its slot).
func (e *engine) markConnHTTP(key string) bool {
	g := e.connGov
	if g == nil || key == "loop" {
		return true
	}
	limit := e.maxConn()
	g.mu.Lock()
	defer g.mu.Unlock()
	if limit >= 8 && g.http >= limit-limit/4 {
		return false
	}
	g.http++
	return true
}

func (e *engine) releaseConnKey(key string, httpClass bool) {
	g := e.connGov
	if g == nil {
		return
	}
	g.mu.Lock()
	defer g.mu.Unlock()
	if key == "loop" {
		if g.loop > 0 {
			g.loop--
		}
		return
	}
	if httpClass && g.http > 0 {
		g.http--
	}
	if g.total > 0 {
		g.total--
	}
	if g.per[key] > 1 {
		g.per[key]--
	} else {
		delete(g.per, key)
	}
}

// releaseConnWrap returns the slot when the wrapped conn closes
// (HTTP connections handed to the web server).
type releaseConnWrap struct {
	net.Conn
	once sync.Once
	e    *engine
	key  string
	http bool
}

func (c *releaseConnWrap) Close() error {
	err := c.Conn.Close()
	c.once.Do(func() { c.e.releaseConnKey(c.key, c.http) })
	return err
}

func (e *engine) frontConn(conn net.Conn, cl *chanListener) {
	key := connKeyOf(conn.RemoteAddr().String())
	if !e.acquireConnKey(key) {
		_ = conn.Close()
		return
	}
	// Panic guard: a panic in classification or in the
	// inbound's NewConnection used to leak the fd and the
	// governor slot forever (the spawn guard recovered, the
	// slot never came back; enough panics fill the cap).
	// handedOff flips once ownership moves to the HTTP
	// server / inbound onClose, which return the slot.
	handedOff := false
	var releaseOnce sync.Once
	release := func() {
		releaseOnce.Do(func() {
			_ = conn.Close()
			e.releaseConnKey(key, false)
		})
	}
	defer func() {
		if rec := recover(); rec != nil {
			if !handedOff {
				release()
			}
			panic(rec)
		}
	}()
	_ = conn.SetReadDeadline(time.Now().Add(readHeaderTimeout))
	var head []byte
	buf := make([]byte, 4096)
	for classifyFront(head) == frontNeedMore {
		n, err := conn.Read(buf)
		if n > 0 {
			head = append(head, buf[:n]...)
		}
		if err != nil || len(head) >= 64<<10 {
			break
		}
	}
	if len(head) == 0 {
		release()
		return
	}
	_ = conn.SetReadDeadline(time.Time{})
	if k := classifyFront(head); k == frontOther || k == frontNeedMore {
		// Neither HTTP nor TLS (including a half-sent token
		// that hit the header deadline): plain site-style 400
		// and close, like any web server handed garbage bytes.
		resp := e.badRequestResponse()
		_ = conn.SetWriteDeadline(time.Now().Add(5 * time.Second))
		_, _ = io.WriteString(conn, resp)
		release()
		return
	}
	if classifyFront(head) == frontHTTP {
		if !e.markConnHTTP(key) {
			release()
			return
		}
		pc := &releaseConnWrap{e: e, key: key, http: true, Conn: &prefixConn{Conn: conn, r: io.MultiReader(bytes.NewReader(head), conn)}}
		handedOff = true
		if !cl.offer(pc) {
			_ = pc.Close()
		}
		return
	}
	// TLS goes straight into the direct inbound in-process: no
	// loopback socket, no relay copy. The already-read head is
	// replayed through prefixConn, the governor slot is returned
	// exactly once when the inbound closes the connection, and a
	// missing inbound (core rebuild window) closes the conn --
	// the same answer the old loopback dial failure gave.
	in := wsInboundByTag("reality")
	if in == nil {
		release()
		return
	}
	pc := &prefixConn{Conn: conn, r: io.MultiReader(bytes.NewReader(head), conn)}
	source := M.ParseSocksaddr(conn.RemoteAddr().String()).Unwrap()
	// Panic inside NewConnection: the deferred guard above
	// only releases when not handed off, so flip the flag
	// and let this local guard close+release on panic
	// (release is once-guarded against onClose).
	handedOff = true
	defer func() {
		if rec := recover(); rec != nil {
			release()
			panic(rec)
		}
	}()
	// Pre-auth deadline: the classification deadline was
	// cleared above, so a TLS peer that never finishes the
	// REALITY handshake held its governor slot forever.
	// NewConnection performs the handshake synchronously and
	// returns once the session is handed to the router, so
	// bounding reads until it returns bounds exactly the
	// unauthenticated phase; the deadline clears on handoff.
	_ = conn.SetReadDeadline(time.Now().Add(30 * time.Second))
	in.inner.NewConnection(withHandoff(context.Background(), conn), pc,
		adapter.InboundContext{Source: source},
		func(error) { release() })
	_ = conn.SetReadDeadline(time.Time{})
	// NewConnection returns once the session is handed to the
	// router; the slot stays held until onClose fires. If the
	// handshake failed synchronously, onClose already ran.
}

// ---------- missing-Host 400 in site style ----------
//
// Go's http server answers an HTTP/1.1 request without a Host
// header itself, in bare stock style unlike anything else the
// site serves, before the handler ever runs. The peek listener
// reads the first request head; a missing/empty Host on
// HTTP/1.1+ (absolute-form targets excepted, they carry the
// host) gets the site's own 400 page and a close, everything
// else is replayed untouched into the server. Later keepalive
// requests on the same connection are the server's business,
// as on any ordinary site.

type hostPeekListener struct {
	net.Listener
	e *engine // for this deployment's 400 variant
}

func (l hostPeekListener) Accept() (net.Conn, error) {
	conn, err := l.Listener.Accept()
	if err != nil {
		return nil, err
	}
	return &hostPeekConn{Conn: conn, e: l.e}, nil
}

type hostPeekConn struct {
	net.Conn
	e       *engine
	buf     []byte
	checked bool
	err     error
}

func (c *hostPeekConn) Read(p []byte) (int, error) {
	if !c.checked {
		c.checked = true
		c.peek()
	}
	if len(c.buf) > 0 {
		n := copy(p, c.buf)
		c.buf = c.buf[n:]
		return n, nil
	}
	if c.err != nil {
		return 0, c.err
	}
	return c.Conn.Read(p)
}

func (c *hostPeekConn) peek() {
	_ = c.Conn.SetReadDeadline(time.Now().Add(readHeaderTimeout))
	defer func() { _ = c.Conn.SetReadDeadline(time.Time{}) }()
	tmp := make([]byte, 4096)
	scanned := 0
	complete := false
	for len(c.buf) < 64<<10 {
		n, err := c.Conn.Read(tmp)
		if n > 0 {
			c.buf = append(c.buf, tmp[:n]...)
		}
		// Incremental head-terminator scan: a slow-drip head
		// must not cost a full rescan per chunk (O(n^2)).
		from := scanned - 3
		if from < 0 {
			from = 0
		}
		complete = headerHeadComplete(c.buf[from:])
		scanned = len(c.buf)
		if err != nil || complete {
			break
		}
	}
	if !complete {
		// Head never completed inside the peek budget. An
		// over-limit head gets the site 400 face (the Go
		// server would otherwise answer its stock 431, a
		// second parser voice); a timed-out or half-closed
		// head is dropped silently instead of replayed for a
		// second header-timeout window on the server.
		if len(c.buf) >= 64<<10 {
			resp := c.e.badRequestResponse()
			_ = c.Conn.SetWriteDeadline(time.Now().Add(5 * time.Second))
			_, _ = io.WriteString(c.Conn, resp)
		}
		c.buf = nil
		c.err = io.EOF
		return
	}
	if malformedHead(c.buf) {
		// Before the rewrites: an OPTIONS * or failed-upgrade
		// head carrying a malformed header used to be rewritten
		// past this check and answered by Go's stock 400.
		resp := c.e.badRequestResponse()
		_ = c.Conn.SetWriteDeadline(time.Now().Add(5 * time.Second))
		_, _ = io.WriteString(c.Conn, resp)
		c.buf = nil
		c.err = io.EOF
		return
	}
	if rewritten, ok := rewriteAsterisk(c.buf); ok {
		// OPTIONS *: Go's server answers it itself (stock 200,
		// or stock 400 without Host) before the handler runs.
		// Rewrite the target to / (splicing a Host if missing)
		// so the handler answers the site's own 404 face.
		c.buf = rewritten
		return
	}
	if rewritten, ok := c.e.rewriteUpgradeClose(c.buf); ok {
		// Failed websocket upgrade (unknown path, or a WS path
		// with a malformed upgrade): splice a close token into
		// the Connection header so the server answers with the
		// ordinary 404 face, emits Connection: close in its
		// canonical position, and closes — instead of leaving
		// the probe hanging on keepalive. Valid upgrades on
		// the real WS paths pass through untouched.
		c.buf = rewritten
		return
	}
	if missingHost(c.buf) {
		// fall through to site-style 400 below
	} else {
		return
	}
	resp := c.e.badRequestResponse()
	_ = c.Conn.SetWriteDeadline(time.Now().Add(5 * time.Second))
	_, _ = io.WriteString(c.Conn, resp)
	c.buf = nil
	c.err = io.EOF
}

func headerHeadComplete(b []byte) bool {
	return bytes.Contains(b, []byte("\r\n\r\n")) || bytes.Contains(b, []byte("\n\n"))
}

// rewriteAsterisk rewrites an OPTIONS * request head to
// OPTIONS / (plus a spliced Host when missing), reporting
// whether the head was asterisk-form at all.
func rewriteAsterisk(head []byte) ([]byte, bool) {
	if !headerHeadComplete(head) {
		return nil, false
	}
	lines := strings.Split(strings.ReplaceAll(string(head), "\r\n", "\n"), "\n")
	fields := strings.Fields(lines[0])
	if len(fields) != 3 || fields[0] != "OPTIONS" || fields[1] != "*" {
		return nil, false
	}
	hasHost := false
	for _, line := range lines[1:] {
		if line == "" {
			break
		}
		if name, value, ok := strings.Cut(line, ":"); ok &&
			strings.EqualFold(strings.TrimSpace(name), "host") &&
			strings.TrimSpace(value) != "" {
			hasHost = true
		}
	}
	lines[0] = fields[0] + " / " + fields[2]
	if !hasHost {
		lines = append([]string{lines[0], "Host: localhost"}, lines[1:]...)
	}
	// Only the head is rewritten; any bytes already read past it
	// (a body, a pipelined request) pass through verbatim.
	for i, line := range lines {
		if line == "" {
			lines = lines[:i+1]
			break
		}
	}
	rest := ""
	if i := strings.Index(string(head), "\r\n\r\n"); i >= 0 {
		rest = string(head[i+4:])
	} else if i := strings.Index(string(head), "\n\n"); i >= 0 {
		rest = string(head[i+2:])
	}
	return []byte(strings.Join(lines, "\r\n") + "\r\n" + rest), true
}

// rewriteUpgradeClose splices a "close" token into the
// Connection header of a failed websocket upgrade — an Upgrade
// header on anything but a well-formed upgrade to a real WS
// path — reporting whether it rewrote the head. The handler
// still answers the ordinary 404 face; the spliced token only
// makes the server close after the reply, exactly as it does
// for an ordinary Connection: close request.
func (e *engine) rewriteUpgradeClose(head []byte) ([]byte, bool) {
	if !headerHeadComplete(head) {
		return nil, false
	}
	lines := strings.Split(strings.ReplaceAll(string(head), "\r\n", "\n"), "\n")
	fields := strings.Fields(lines[0])
	if len(fields) != 3 {
		return nil, false
	}
	hdr := map[string][]string{}
	connIdx, blankIdx := -1, -1
	for i, line := range lines[1:] {
		if line == "" {
			blankIdx = i + 1
			break
		}
		name, value, ok := strings.Cut(line, ":")
		if !ok {
			continue
		}
		name = strings.ToLower(strings.TrimSpace(name))
		hdr[name] = append(hdr[name], strings.TrimSpace(value))
		if name == "connection" && connIdx < 0 {
			connIdx = i + 1
		}
	}
	if len(hdr["upgrade"]) == 0 || blankIdx < 0 {
		return nil, false
	}
	hasToken := func(name, token string) bool {
		for _, v := range hdr[name] {
			for _, t := range strings.Split(v, ",") {
				if strings.EqualFold(strings.TrimSpace(t), token) {
					return true
				}
			}
		}
		return false
	}
	if hasToken("connection", "close") {
		return nil, false // already closing; nothing to splice
	}
	path := requestTargetPath(fields[1])
	first := func(name string) string {
		if len(hdr[name]) > 0 {
			return hdr[name][0]
		}
		return ""
	}
	valid := wsUpgradeShape(fields[0], fields[2], hdr["upgrade"][0],
		first("connection"), first("sec-websocket-key"),
		first("sec-websocket-version")) &&
		(path == e.wsPath(0) || path == e.wsPath(1) || path == e.wsPath(2))
	if valid {
		return nil, false // real WS node path: untouched
	}
	if connIdx >= 0 {
		lines[connIdx] = strings.TrimRight(lines[connIdx], " \t") + ", close"
	} else {
		lines = append(lines[:blankIdx],
			append([]string{"Connection: close"}, lines[blankIdx:]...)...)
		blankIdx++
	}
	// Only the head is rewritten; any bytes already read past it
	// (a body, a pipelined request) pass through verbatim.
	lines = lines[:blankIdx+1]
	rest := ""
	if i := strings.Index(string(head), "\r\n\r\n"); i >= 0 {
		rest = string(head[i+4:])
	} else if i := strings.Index(string(head), "\n\n"); i >= 0 {
		rest = string(head[i+2:])
	}
	return []byte(strings.Join(lines, "\r\n") + "\r\n" + rest), true
}

// requestTargetPath extracts the path from a request target in
// origin-form or absolute-form, dropping any query.
func requestTargetPath(target string) string {
	if i := strings.Index(target, "://"); i >= 0 {
		rest := target[i+3:]
		if j := strings.Index(rest, "/"); j >= 0 {
			target = rest[j:]
		} else {
			target = "/"
		}
	}
	if i := strings.Index(target, "?"); i >= 0 {
		target = target[:i]
	}
	if unescaped, err := url.PathUnescape(target); err == nil {
		target = unescaped
	}
	return target
}

// malformedHead reports whether a complete request head is
// syntactically off in a way Go's parser would answer itself in
// stock plain text (two-token request line, unknown HTTP
// version, header line without a colon). Those get the site's
// own 400 face instead, so no second parser voice leaks.
// headOnly truncates a peek buffer to the request head: the
// peek read may already hold body bytes from the same packet
// (a multipart preview upload), and body bytes are not head
// syntax -- scanning them for control bytes misjudged every
// binary upload that arrived in one segment as malformed.
func headOnly(head []byte) []byte {
	if i := bytes.Index(head, []byte("\r\n\r\n")); i >= 0 {
		return head[:i+4]
	}
	if i := bytes.Index(head, []byte("\n\n")); i >= 0 {
		return head[:i+2]
	}
	return head
}

func malformedHead(head []byte) bool {
	if !headerHeadComplete(head) {
		return false
	}
	head = headOnly(head)
	lines := strings.Split(strings.ReplaceAll(string(head), "\r\n", "\n"), "\n")
	fields := strings.Fields(lines[0])
	if len(fields) != 3 || strings.Count(lines[0], " ") != 2 {
		return true
	}
	if !validToken(fields[0]) {
		return true
	}
	// Request-target forms Go accepts: origin (/...),
	// asterisk (*), absolute (scheme://...), and CONNECT
	// authority-form. Anything else (bare "foo") is Go's
	// stock 400 before the handler runs.
	target := fields[1]
	if !strings.HasPrefix(target, "/") && target != "*" &&
		!strings.Contains(target, "://") && fields[0] != "CONNECT" {
		return true
	}
	if i := strings.Index(target, "://"); i >= 0 && !validToken(target[:i]) {
		return true
	}
	for i := 0; i < len(fields[1]); i++ {
		if fields[1][i] == '%' && (i+2 >= len(fields[1]) || !isHexDigit(fields[1][i+1]) || !isHexDigit(fields[1][i+2])) {
			return true
		}
	}
	for _, c := range head {
		if (c < 0x20 && c != '\r' && c != '\n' && c != '\t') || c == 0x7f {
			return true
		}
	}
	if fields[2] != "HTTP/1.0" && fields[2] != "HTTP/1.1" {
		return true
	}
	hosts, cls := 0, map[string]bool{}
	for _, line := range lines[1:] {
		if line == "" {
			break
		}
		if line[0] == ' ' || line[0] == '\t' {
			return true // obs-fold: Go answers stock 400
		}
		name, value, ok := strings.Cut(line, ":")
		if !ok || !validToken(name) {
			return true
		}
		switch strings.ToLower(name) {
		case "host":
			hosts++
			if hosts > 1 {
				return true
			}
		case "expect":
			if !strings.EqualFold(strings.TrimSpace(value), "100-continue") {
				return true
			}
		case "transfer-encoding":
			if !strings.EqualFold(strings.TrimSpace(value), "chunked") {
				return true
			}
		case "content-length":
			v := strings.TrimSpace(value)
			if v == "" {
				return true
			}
			for _, c := range v {
				if c < '0' || c > '9' {
					return true
				}
			}
			cls[v] = true
			if len(cls) > 1 {
				return true
			}
		}
	}
	return false
}

// validToken reports whether s is an RFC 7230 token (method
// and header names): Go's parser stock-400s anything else.
func validToken(s string) bool {
	if s == "" {
		return false
	}
	for i := 0; i < len(s); i++ {
		c := s[i]
		if c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' ||
			c >= '0' && c <= '9' {
			continue
		}
		switch c {
		case '!', '#', '$', '%', '&', '\'', '*', '+', '-', '.', '^', '_', '`', '|', '~':
			continue
		}
		return false
	}
	return true
}

func isHexDigit(c byte) bool {
	return c >= '0' && c <= '9' || c >= 'a' && c <= 'f' || c >= 'A' && c <= 'F'
}

// missingHost reports whether a complete-enough request head is
// HTTP/1.1+ with neither a Host header nor an absolute target.
func missingHost(head []byte) bool {
	lines := strings.Split(strings.ReplaceAll(string(headOnly(head)), "\r\n", "\n"), "\n")
	if len(lines) == 0 {
		return false
	}
	fields := strings.Fields(lines[0])
	if len(fields) != 3 || !strings.HasPrefix(fields[2], "HTTP/") {
		return false
	}
	if fields[2] == "HTTP/1.0" || strings.Contains(fields[1], "://") {
		return false
	}
	if fields[0] == "OPTIONS" && fields[1] == "*" {
		return false // asterisk-form: peek splices Host, handler 404s
	}
	for _, line := range lines[1:] {
		if line == "" {
			break
		}
		if name, value, ok := strings.Cut(line, ":"); ok &&
			strings.EqualFold(strings.TrimSpace(name), "host") &&
			strings.TrimSpace(value) != "" {
			return false
		}
	}
	return headerHeadComplete(head)
}

// ---------- watchdog: health check + self-heal ----------

// udpPortOwnedBySelf reports whether this process holds a
// UDP socket on port, via /proc/net/udp{,6} inodes matched
// against our own fd symlinks.
func udpPortOwnedBySelf(port int) bool {
	own := map[string]bool{}
	if entries, err := os.ReadDir("/proc/self/fd"); err == nil {
		for _, en := range entries {
			if link, err := os.Readlink("/proc/self/fd/" + en.Name()); err == nil &&
				strings.HasPrefix(link, "socket:[") {
				own[strings.TrimSuffix(strings.TrimPrefix(link, "socket:["), "]")] = true
			}
		}
	}
	if len(own) == 0 {
		return false
	}
	for _, table := range []string{"/proc/net/udp", "/proc/net/udp6"} {
		raw, err := os.ReadFile(table)
		if err != nil {
			continue
		}
		for _, line := range strings.Split(string(raw), "\n")[1:] {
			fields := strings.Fields(line)
			if len(fields) < 10 {
				continue
			}
			local := fields[1]
			i := strings.LastIndex(local, ":")
			if i < 0 {
				continue
			}
			p, err := strconv.ParseInt(local[i+1:], 16, 32)
			if err == nil && int(p) == port && own[fields[9]] {
				return true
			}
		}
	}
	return false
}

func (e *engine) checkOnce() (tcpOK, udpOK, httpOK, vmessOK bool) {
	// Front-door probe must prove the accept loop and handler
	// answer, not just that the kernel completes handshakes
	// into the backlog of a dead listener.
	if c, err := net.DialTimeout("tcp", fmt.Sprintf("127.0.0.1:%d", e.port), 2*time.Second); err == nil {
		_ = c.SetDeadline(time.Now().Add(2 * time.Second))
		_, _ = io.WriteString(c, "HEAD /robots.txt HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n")
		buf := make([]byte, 64)
		n, _ := c.Read(buf)
		tcpOK = strings.HasPrefix(string(buf[:n]), "HTTP/")
		_ = c.Close()
	}
	// The websocket inbounds live inside the mux and the direct
	// inbound behind the front door (no listener of their own):
	// health must not claim the nodes work while any inbound is
	// unregistered.
	vmessOK = wsInboundByTag("vmess-ws") != nil &&
		wsInboundByTag("vless-ws") != nil &&
		wsInboundByTag("trojan-ws") != nil &&
		wsInboundByTag("reality") != nil
	// UDP port occupied => HY2 may hold it, or a foreign
	// process may: binding failure alone used to claim health
	// either way. Only our own socket counts.
	if pc, err := net.ListenPacket("udp", fmt.Sprintf(":%d", e.port)); err != nil {
		udpOK = udpPortOwnedBySelf(e.port)
	} else {
		_ = pc.Close()
	}
	client := &http.Client{Timeout: 2 * time.Second}
	if resp, err := client.Get(fmt.Sprintf("http://127.0.0.1:%d/healthz", e.currentArgoPort())); err == nil {
		_ = resp.Body.Close()
		httpOK = resp.StatusCode == 200
	}
	return
}

func (e *engine) watchdog() {
	intervalSec := envInt(envWatchdogSec, 15)
	if intervalSec < 5 {
		intervalSec = 5
	}
	if intervalSec > 3600 {
		intervalSec = 3600
	}
	interval := time.Duration(intervalSec) * time.Second
	fails := 0
	publishFails := 0
	for {
		select {
		case <-e.quit:
			return
		case <-time.After(jittered(interval, 0.2)):
		}
		e.refreshCountryIfStale()
		tcpOK, udpOK, httpOK, vmessOK := e.checkOnce()
		allOK := tcpOK && udpOK && httpOK && vmessOK
		if allOK {
			publishFails = 0
		} else {
			publishFails++
		}
		e.mu.Lock()
		e.lastCheck = time.Now()
		wasHealthy := e.coreHealthy
		// Publish hysteresis: two consecutive bad checks
		// withdraw, one good check republishes -- a single
		// flaky probe must not clear client subscriptions.
		e.coreHealthy = allOK || publishFails < 2
		if allOK {
			e.health = "ok"
		} else {
			e.health = "degraded"
			debugf("check tcp=%v udp=%v http=%v origin=%v", tcpOK, udpOK, httpOK, vmessOK)
		}
		e.mu.Unlock()
		e.mu.Lock()
		nowHealthy := e.coreHealthy
		e.mu.Unlock()
		if wasHealthy != nowHealthy {
			e.publishNodes()
		}
		if tcpOK && udpOK && httpOK && vmessOK {
			if fails > 0 {
				logf("site: recovered")
			}
			fails = 0
			continue
		}
		fails++
		logf("site: service degraded")
		if fails < 3 {
			continue
		}
		// Self-heal: rebuild what is dead, keep identity/config.
		// Never resurrect a stopped engine, and never race a
		// console save/apply rebuild.
		select {
		case <-e.quit:
			return
		default:
		}
		e.heal(tcpOK, udpOK, httpOK, vmessOK)
		fails = 0
	}
}

// heal rebuilds what the watchdog found dead, under the
// lifecycle lock. The unlock is deferred: a panic anywhere in
// the rebuild used to leave lifecycleMu held forever (the
// supervisor recovered the watchdog, but every later save and
// heal wedged behind the dead lock).
func (e *engine) heal(tcpOK, udpOK, httpOK, vmessOK bool) {
	e.lifecycleMu.Lock()
	defer e.lifecycleMu.Unlock()
	select {
	case <-e.quit:
		return
	default:
	}
	e.mu.Lock()
	e.healCount++
	oldBox, oldSrv := e.box, e.httpSrv
	e.mu.Unlock()
	logf("site: restarting the service core")
	if !httpOK && oldSrv != nil {
		_ = oldSrv.Close()
		_ = e.startHTTP()
	}
	if !tcpOK || !udpOK || !vmessOK {
		if oldBox != nil {
			_ = oldBox.Close()
		}
		if !tcpOK {
			e.mu.Lock()
			fln := e.frontLn
			e.mu.Unlock()
			if fln != nil {
				_ = fln.Close()
			}
		}
		time.Sleep(time.Second)
		select {
		case <-e.quit:
			return
		default:
		}
		if !tcpOK {
			if err := e.startFront(); err != nil {
				logf("site: front door restart failed")
			}
		}
		if err := e.startBox(); err != nil {
			logf("site: service core restart failed")
		} else {
			logf("site: service core restarted")
		}
	}
}

// tunnelProbeLoop is the data-plane keepalive (manual P2:
// low frequency, probe only ourselves, publish only the
// living). Registration alone does not prove traffic flows:
// a connector can stay registered while the data plane is
// dead. Every jittered few minutes it fetches our own tunnel
// hostname root like an ordinary visitor; two consecutive
// failures withdraw tunnel nodes, and failures spanning
// probeRestartWindow restart the connector mechanism as the
// console button. No panel-log detail: at
// most the neutral retrying line the supervisor already uses.
func (e *engine) tunnelProbeLoop() {
	ps := &tunnelProbeState{}
	last := time.Now()
	long := probeWait(probeJitter())
	for {
		select {
		case <-e.quit:
			return
		case <-time.After(5 * time.Second):
		}
		// Verified: 4-7 minute jitter (no metronome pattern,
		// fake-live correction inside ~10 minutes worst case
		// instead of ~45). Unverified or already failing:
		// 45s cadence so publish/recovery is prompt. The
		// wait is re-evaluated on each 5s tick: a fresh
		// registration must not sit unpublished behind a
		// long sleep chosen while the tunnel was down.
		e.mu.Lock()
		verified, up := e.tunnelVerified, e.tunnelUp
		e.mu.Unlock()
		wait := long
		if up && (!verified || ps.fails > 0) {
			wait = 45 * time.Second
		}
		if time.Since(last) < wait {
			continue
		}
		e.tunnelProbeStep(ps)
		last = time.Now()
		long = probeWait(probeJitter())
	}
}

// maxUnverifiedRounds bounds registered-but-never-reachable:
// about nine minutes of 45s verify rounds, then the connector
// restarts instead of holding unpublished nodes forever. The
// window is deliberately long: a quick-tunnel restart changes
// the hostname, and a shorter window turned brief egress
// trouble into a hostname rotation.
const maxUnverifiedRounds = 12

// probeRestartWindow is how long data-plane probe failures
// must span before the connector restarts. Withdrawal stays
// at two consecutive failures (publish honestly), but the
// probe measures the whole server-egress -> edge -> origin
// chain: egress DNS/routing trouble fails probes while the
// connector is still alive, and restarting then kills a
// working tunnel and rotates the quick hostname for nothing.
const probeRestartWindow = 9 * time.Minute

// tunnelProbeState is the probe loop's failure counting across
// ticks, factored out so tests can drive ticks without waits.
type tunnelProbeState struct {
	fails      int
	firstFail  time.Time // first failure of the current streak
	epoch      uint64
	host       string
	withdrawn  bool // nodes withdrawn at fails==2, awaiting recovery/restart
	unverified int  // verify rounds started without ever succeeding
	guardGen   uint64
}

func (ps *tunnelProbeState) reset() { *ps = tunnelProbeState{} }

// tunnelProbeStep is one probe tick. The counting bug this
// shape prevents: at fails==2 the tunnel is marked unverified
// to withdraw nodes, and the old loop then took the
// unverified/verify branch forever, so fails never reached
// the >=3 connector-restart threshold. While withdrawn the
// step keeps probing itself: a success re-verifies and
// republishes, the third consecutive failure restarts.
// noteTunnelDataDeath counts a fixed-tunnel data-plane death
// across connector rounds. The fixed hostname is the owner's
// identity, so we never degrade to quick and change it; at
// two deaths we alarm plainly (console warning + one TG)
// why the three Argo nodes are offline. Verified recovery
// clears the episode.
func (e *engine) noteTunnelDataDeath() {
	e.mu.Lock()
	if !e.tunnelFixed {
		e.mu.Unlock()
		return
	}
	e.tunnelDataFails++
	alarm := e.tunnelDataFails >= 2 && !e.tunnelDataAlarm
	if alarm {
		e.tunnelDataAlarm = true
	}
	host := e.tunnelHost
	e.mu.Unlock()
	recordConsoleDiag("fixed tunnel data-plane death count reached alarm threshold")
	if alarm && e.tgEnabled() {
		spawn("notice-alarm", func() {
			_ = e.tgSend("固定隧道数据面连续不通，Argo 三节点已下线（未降级临时隧道，固定域名不变）。请检查固定隧道域名/源站端口/协议，控制台有详情。入口：" + host)
		})
	}
}

func (e *engine) clearTunnelDataAlarm() {
	e.mu.Lock()
	e.tunnelDataFails, e.tunnelDataAlarm = 0, false
	e.mu.Unlock()
}

func (e *engine) tunnelProbeStep(ps *tunnelProbeState) {
	e.mu.Lock()
	gen := e.tunnelGuardGen
	e.mu.Unlock()
	if ps.guardGen != gen {
		ps.reset()
		ps.guardGen = gen
	}
	if !e.tunnelEnabled() {
		ps.reset()
		return
	}
	if !e.tunnelProbeOn() {
		// Probe switched off while registered-but-
		// unverified: publish on registration instead
		// of holding nodes forever.
		ps.reset()
		e.verifyOnProbeOff()
		return
	}
	e.mu.Lock()
	host, up, epoch, verified := e.tunnelHost, e.tunnelUp, e.tunnelEpoch, e.tunnelVerified
	e.mu.Unlock()
	if !up || host == "" {
		ps.reset()
		return
	}
	if (ps.fails > 0 || ps.unverified > 0) && (ps.epoch != epoch || ps.host != host) {
		ps.reset() // failures belonged to a previous round
	}
	if verified {
		ps.unverified = 0
	}
	if verified && ps.withdrawn {
		ps.reset() // verify sequence recovered it meanwhile
		return
	}
	if !verified && !ps.withdrawn {
		// Publish gate still closed: run the verify
		// sequence (single-flight via tunnelVerifyKey).
		e.mu.Lock()
		vh, ve, spawnVerify := e.maybeVerifyTunnelLocked()
		e.mu.Unlock()
		if spawnVerify {
			// A new verify round means the previous ones
			// failed. Registered but never reachable must
			// not stay that way forever.
			if ps.unverified >= maxUnverifiedRounds {
				e.mu.Lock()
				stillOn := e.tunnelProbeOnLocked() && e.tunnelEnabledLocked() && e.tunnelGuardGen == gen
				if stillOn {
					e.tunnelVerifyKey = ""
				}
				e.mu.Unlock()
				if !stillOn {
					ps.reset()
					ps.guardGen = gen
					return
				}
				ps.reset()
				e.noteTunnelDataDeath()
				logf("site: remote connection unavailable, retrying")
				e.restartTunnel()
				return
			}
			ps.unverified++
			ps.epoch, ps.host = epoch, host
			spawn("remote-verify", func() { e.verifyTunnel(vh, ve) })
		}
		return
	}
	ok := tunnelProbeFn(host, e.outboundUA())
	// Identity check on the way back: if the tunnel was
	// restarted or re-pointed while the probe was in
	// flight, the result belongs to the old round and
	// must not count against (or for) the new one.
	e.mu.Lock()
	current := epoch == e.tunnelEpoch && host == e.tunnelHost && e.tunnelUp
	guardOff := !e.tunnelProbeOnLocked()
	enabled := e.tunnelEnabledLocked()
	sameGen := e.tunnelGuardGen == gen
	e.mu.Unlock()
	if !current {
		return
	}
	if guardOff || !enabled || !sameGen {
		// Guard switched while probe in flight: result
		// must not withdraw/restart under new mode.
		ps.reset()
		ps.guardGen = gen
		if guardOff && enabled {
			e.verifyOnProbeOff()
		}
		return
	}
	if ok {
		e.clearTunnelDataAlarm()
		wasWithdrawn := ps.withdrawn
		ps.reset()
		if wasWithdrawn {
			e.mu.Lock()
			if epoch == e.tunnelEpoch && host == e.tunnelHost && e.tunnelUp {
				e.tunnelVerified = true
				e.tunnelVerifyKey = ""
			}
			e.mu.Unlock()
			e.publishNodes()
		}
		return
	}
	if ps.epoch != epoch || ps.host != host {
		ps.fails, ps.epoch, ps.host = 0, epoch, host
		ps.firstFail = time.Time{}
	}
	if ps.fails == 0 {
		ps.firstFail = time.Now()
	}
	ps.fails++
	debugf("remote probe failed count=%d", ps.fails)
	if ps.fails == 2 {
		// Two consecutive data-plane failures: stop
		// advertising tunnel nodes now instead of
		// waiting for the restart threshold.
		ps.withdrawn = true
		e.mu.Lock()
		if epoch == e.tunnelEpoch && host == e.tunnelHost {
			e.tunnelVerified = false
			e.tunnelVerifyKey = ""
		}
		e.mu.Unlock()
		e.publishNodes()
	}
	if ps.fails >= 3 && time.Since(ps.firstFail) >= probeRestartWindow {
		ps.reset()
		e.noteTunnelDataDeath()
		logf("site: remote connection unavailable, retrying")
		e.restartTunnel()
	}
}

// jittered spreads a periodic wait by +-spread (0..1 fraction)
// with fresh randomness each cycle, so long-running loops do not
// tick on a fixed metronome an observer can fingerprint. The
// mean stays at base: health/recovery latency is unchanged.
func jittered(base time.Duration, spread float64) time.Duration {
	if base <= 0 || spread <= 0 {
		return base
	}
	b := make([]byte, 2)
	if _, err := io.ReadFull(rand.Reader, b); err != nil {
		return base
	}
	frac := float64(int(b[0])<<8|int(b[1])) / 65535.0 // 0..1
	return time.Duration(float64(base) * (1 - spread + 2*spread*frac))
}

// probeWait is the verified-probe cadence: 4 minutes plus a
// sub-3-minute jitter at nanosecond grain. The old inline form
// (jitter%3)*time.Minute collapsed to whole minutes only
// (4/5/6), a metronome an observer could fingerprint.
func probeWait(jitter time.Duration) time.Duration {
	return 4*time.Minute + jitter%(3*time.Minute)
}

// probeJitter returns a 0-7 minute random offset.
func probeJitter() time.Duration {
	b := make([]byte, 2)
	if _, err := io.ReadFull(rand.Reader, b); err != nil {
		return 0
	}
	return time.Duration(int(b[0])<<8|int(b[1])) % (7 * time.Minute)
}

// probeTunnelHost fetches https://host/ and reports whether
// the answer is our own site face: HTTP 200 carrying the
// public homepage title. A Cloudflare error page, a redirect
// elsewhere, or some other origin answering on the hostname
// all count as a dead data plane even if the connector still
// claims registration (status-code-only checks called any
// 200-499 alive).
func probeTunnelHost(host, ua string) bool {
	client := &http.Client{
		Timeout: 10 * time.Second,
		CheckRedirect: func(req *http.Request, via []*http.Request) error {
			return http.ErrUseLastResponse
		},
	}
	req, err := http.NewRequest(http.MethodGet, "https://"+host+"/", nil)
	if err != nil {
		return false
	}
	// Same per-deployment agent as every other outbound request;
	// the stock Go client agent would be a fixed signature on
	// exactly the traffic that proves the tunnel data plane.
	req.Header.Set("User-Agent", ua)
	resp, err := client.Do(req)
	if err != nil {
		return false
	}
	defer resp.Body.Close()
	body, _ := io.ReadAll(io.LimitReader(resp.Body, 64<<10))
	return resp.StatusCode == http.StatusOK && bytes.Contains(body, []byte("Driftline"))
}

// withdrawTunnelLocked clears every live-tunnel claim.
// Caller holds e.mu. Host/domain clearing stays with callers
// that also change form; this clears liveness only.
func (e *engine) withdrawTunnelLocked() {
	e.tunnelUp = false
	e.tunnelConnMask = nil
	e.tunnelConnAnon = 0
	e.tunnelVerified = false
	e.tunnelVerifyKey = ""
	e.clearTunnelLocationsLocked()
}

// tunnelLiveLocked is the counted liveness: indexed plus
// anonymous edge connections. Caller holds e.mu.
func (e *engine) tunnelLiveLocked() int {
	return len(e.tunnelConnMask) + e.tunnelConnAnon
}

// Test seam: data-plane probe (shrunk/stubbed by unit tests).
var tunnelProbeFn = probeTunnelHost

// verifyTunnel confirms the data plane for one host/epoch
// before tunnel nodes publish or TG fires: registration alone
// proved only that the connector talked to the edge, not that
// visitors can reach us. A few quick attempts cover edge/DNS
// propagation without delaying a healthy publish by more than
// one probe RTT; persistent failure stays unpublished and the
// probe loop keeps retrying on its short unverified cadence.
func (e *engine) verifyTunnel(host string, epoch uint64) {
	// The single-flight key is released on EVERY exit --
	// quit, superseded, success, failure, and panic (the
	// spawn guard recovers, but a wedged key would block
	// verification for this host/epoch forever and tunnel
	// nodes would never publish). Only our own key clears.
	defer func() {
		e.mu.Lock()
		if e.tunnelVerifyKey == host+"|"+strconv.FormatUint(epoch, 10) {
			e.tunnelVerifyKey = ""
		}
		e.mu.Unlock()
	}()
	for attempt := 0; attempt < 4; attempt++ {
		if attempt > 0 {
			select {
			case <-e.quit:
				return
			case <-time.After(time.Duration(1<<uint(attempt-1)) * time.Second):
			}
		}
		if !e.tunnelProbeOn() || !e.tunnelEnabled() {
			return
		}
		e.mu.Lock()
		current := epoch == e.tunnelEpoch && host == e.tunnelHost && e.tunnelUp
		e.mu.Unlock()
		if !current {
			return
		}
		if tunnelProbeFn(host, e.outboundUA()) {
			e.mu.Lock()
			if epoch == e.tunnelEpoch && host == e.tunnelHost && e.tunnelUp {
				e.tunnelVerified = true
				e.tunnelVerifyKey = ""
				e.tunnelDataFails, e.tunnelDataAlarm = 0, false
				e.mu.Unlock()
				e.publishNodes()
				return
			}
			e.mu.Unlock()
			return
		}
	}
	e.mu.Lock()
	if epoch == e.tunnelEpoch && host == e.tunnelHost {
		e.tunnelVerifyKey = "" // probe loop may re-arm
	}
	e.mu.Unlock()
	debugf("remote data-plane not confirmed yet, holding publish")
}

// maybeVerifyTunnelLocked decides, after a registration or
// hostname promotion, whether publish may proceed now.
// Caller holds e.mu; returns a verify job to spawn after
// unlocking, or nil. Probe disabled by the owner publishes on
// registration exactly as before.
func (e *engine) maybeVerifyTunnelLocked() (host string, epoch uint64, spawnVerify bool) {
	if !e.tunnelUp || e.tunnelHost == "" {
		return "", 0, false
	}
	if !e.tunnelProbeOnLocked() {
		e.tunnelVerified = true
		return "", 0, false
	}
	if e.tunnelVerified {
		return "", 0, false
	}
	key := e.tunnelHost + "|" + strconv.FormatUint(e.tunnelEpoch, 10)
	if e.tunnelVerifyKey == key {
		return "", 0, false
	}
	e.tunnelVerifyKey = key
	return e.tunnelHost, e.tunnelEpoch, true
}

// verifyOnProbeOff publishes a registered tunnel whose owner
// switched the data-plane probe off after registration but
// before verification: registration alone is the publish gate
// in that mode, exactly as maybeVerifyTunnelLocked treats a
// fresh registration. No-op while the probe is on, the tunnel
// is down, or it is already verified.
func (e *engine) verifyOnProbeOff() {
	e.mu.Lock()
	if e.tunnelProbeOnLocked() || !e.tunnelEnabledLocked() {
		e.mu.Unlock()
		return
	}
	// Guard off: fixed data-plane alarm episode is over;
	// nodes publish on registration, warning must not linger.
	e.tunnelDataFails, e.tunnelDataAlarm = 0, false
	if e.tunnelHost == "" || (e.tunnelUp && e.tunnelVerified) {
		e.mu.Unlock()
		return
	}
	e.tunnelUp, e.tunnelVerified = true, true
	e.tunnelVerifyKey = ""
	e.mu.Unlock()
	e.publishNodes()
}

// keepPublishedLocked: guard-off round keeps published host,
// but live-connection bookkeeping belongs to dead round.
func (e *engine) keepPublishedLocked() {
	e.tunnelUp, e.tunnelVerified = true, true
	e.tunnelConnMask = nil
	e.tunnelConnAnon = 0
	e.tunnelVerifyKey = ""
	e.clearTunnelLocationsLocked()
}

// tunnelSupervisor restarts the connector with backoff until Stop.
func (e *engine) tunnelSupervisor() {
	backoff := 5 * time.Second
	for {
		if !e.tunnelEnabled() {
			e.mu.Lock()
			wasUp := e.tunnelUp || e.tunnelHost != ""
			e.withdrawTunnelLocked()
			e.tunnelHost, e.tunnelDomain = "", ""
			e.tunnelCfgFP = ""
			e.tunnelEpoch++
			e.mu.Unlock()
			if wasUp {
				// Withdraw tunnel nodes and let the direct-only
				// notice fire through the ready gate.
				e.publishNodes()
			}
			select {
			case <-e.quit:
				return
			case <-e.tunnelRestart:
				continue
			case <-time.After(jittered(30*time.Second, 0.25)):
				continue
			}
		}
		roundStart := time.Now()
		manual, registered := e.runTunnel()
		select {
		case <-e.quit:
			return
		default:
		}
		e.mu.Lock()
		wasUp := e.tunnelUp
		keepPublished := !e.tunnelProbeOnLocked() && e.tunnelHost != "" && e.tunnelEnabledLocked()
		if keepPublished {
			e.keepPublishedLocked()
			// Guard off: a connector round ending is
			// registration supervision's to retry; the
			// published hostname stays until a new
			// registration promotes a different one, so
			// the subscription does not flap per round.
			// Config fingerprint is kept too, so the
			// next round recognises the same config and
			// preserves the host (see runTunnel).
		} else {
			e.withdrawTunnelLocked()
			e.tunnelCfgFP = ""
		}
		e.tunnelRestarts++
		terr := e.tunnelErr
		e.mu.Unlock()
		if wasUp && !keepPublished {
			e.publishNodes()
		}
		if strings.Contains(terr, "429") || strings.Contains(strings.ToLower(terr), "too many") {
			if backoff < 5*time.Minute {
				backoff = 5 * time.Minute
			}
			logf("site: remote connection unavailable, retrying")
		}
		if manual {
			backoff = 5 * time.Second
			continue
		}
		// A round that registered and stayed up resets the
		// backoff: the grown wait was earned by earlier
		// failures, and punishing a healthy round's eventual
		// death with a minute (or a stale 429's five) only
		// delays recovery. A register-and-die flap keeps the
		// grown backoff.
		if registered && time.Since(roundStart) > 2*time.Minute {
			backoff = 5 * time.Second
		}
		select {
		case <-e.quit:
			return
		case <-e.tunnelRestart:
			backoff = 5 * time.Second
		case <-time.After(jittered(backoff, 0.25)):
		}
		if backoff < 60*time.Second {
			backoff *= 2
		}
	}
}

// ---------- websocket inbounds inside the mux ----------
//
// The three tunnel inbounds used to listen on their own loopback
// ports, where a bare probe got an empty 404 unlike anything the
// site itself serves. Instead the mux upgrades the websocket on
// the site face (unknown or bare paths get the site's own 404,
// then the connection closes) and injects the upgraded
// connection into the protocol inbound, which therefore opens
// no listener at all. The inner inbound is constructed exactly
// as upstream would (transport options included, so protocol
// quirks like VMess header protection keep their paired
// setting) but never started: its Start is what would bind the
// loopback port. Early-data handling mirrors upstream's
// websocket transport server.

type wsInbound struct {
	inner       adapter.TCPInjectableInbound
	tag         string
	typ         string
	path        string
	earlyHeader string
}

var wsInbounds sync.Map // tag -> *wsInbound, live box only

func wsInboundByTag(tag string) *wsInbound {
	if v, ok := wsInbounds.Load(tag); ok {
		return v.(*wsInbound)
	}
	return nil
}

func wrapWSInbound(tag string, inner adapter.Inbound, tr *option.V2RayTransportOptions) (adapter.Inbound, error) {
	if tr == nil || tr.Type != "ws" {
		// The direct (REALITY) inbound carries no transport: wrap
		// it the same way so its Start never binds a listener and
		// the front door injects TLS connections in-process. Its
		// TLS config Start/Close are no-ops upstream (reality
		// server config), so skipping inner.Start loses nothing;
		// NewConnection performs the handshake itself. Any other
		// transport-less inbound keeps upstream behaviour.
		if tag != "reality" {
			return inner, nil
		}
		inj, ok := inner.(adapter.TCPInjectableInbound)
		if !ok {
			return nil, fmt.Errorf("inbound %s is not injectable", tag)
		}
		return &wsInbound{inner: inj, tag: tag, typ: inner.Type()}, nil
	}
	inj, ok := inner.(adapter.TCPInjectableInbound)
	if !ok {
		return nil, fmt.Errorf("inbound %s is not injectable", tag)
	}
	path := tr.WebsocketOptions.Path
	if !strings.HasPrefix(path, "/") {
		path = "/" + path
	}
	return &wsInbound{
		inner: inj, tag: tag, typ: inner.Type(), path: path,
		earlyHeader: tr.WebsocketOptions.EarlyDataHeaderName,
	}, nil
}

// The pre-auth read deadline must end when authentication
// does. NewConnection returning is not that moment for
// multiplexed sessions, whose demux loop may run inside it
// (XUDP over mux died at exactly 30s). The first hand-off to
// the router is: it only happens for an authenticated peer,
// and upstream preserves the context through mux demux.
type handoffKey struct{}

func withHandoff(ctx context.Context, conn net.Conn) context.Context {
	var once sync.Once
	return context.WithValue(ctx, handoffKey{}, func() {
		once.Do(func() { _ = conn.SetReadDeadline(time.Time{}) })
	})
}

func signalHandoff(ctx context.Context) {
	if done, ok := ctx.Value(handoffKey{}).(func()); ok {
		done()
	}
}

type handoffRouter struct{ adapter.Router }

func (r handoffRouter) RouteConnectionEx(ctx context.Context, conn net.Conn, metadata adapter.InboundContext, onClose N.CloseHandlerFunc) {
	signalHandoff(ctx)
	r.Router.RouteConnectionEx(ctx, conn, metadata, onClose)
}

func (r handoffRouter) RoutePacketConnectionEx(ctx context.Context, conn N.PacketConn, metadata adapter.InboundContext, onClose N.CloseHandlerFunc) {
	signalHandoff(ctx)
	r.Router.RoutePacketConnectionEx(ctx, conn, metadata, onClose)
}

func registerWSInbounds(reg *inbound.Registry) {
	inbound.Register[option.VMessInboundOptions](reg, "vmess",
		func(ctx context.Context, router adapter.Router, logger log.ContextLogger, tag string, options option.VMessInboundOptions) (adapter.Inbound, error) {
			inner, err := vmess.NewInbound(ctx, handoffRouter{router}, logger, tag, options)
			if err != nil {
				return nil, err
			}
			return wrapWSInbound(tag, inner, options.Transport)
		})
	inbound.Register[option.VLESSInboundOptions](reg, "vless",
		func(ctx context.Context, router adapter.Router, logger log.ContextLogger, tag string, options option.VLESSInboundOptions) (adapter.Inbound, error) {
			inner, err := vless.NewInbound(ctx, handoffRouter{router}, logger, tag, options)
			if err != nil {
				return nil, err
			}
			return wrapWSInbound(tag, inner, options.Transport)
		})
	inbound.Register[option.TrojanInboundOptions](reg, "trojan",
		func(ctx context.Context, router adapter.Router, logger log.ContextLogger, tag string, options option.TrojanInboundOptions) (adapter.Inbound, error) {
			inner, err := trojan.NewInbound(ctx, handoffRouter{router}, logger, tag, options)
			if err != nil {
				return nil, err
			}
			return wrapWSInbound(tag, inner, options.Transport)
		})
}

func (in *wsInbound) Type() string { return in.typ }
func (in *wsInbound) Tag() string  { return in.tag }

func (in *wsInbound) Start(stage adapter.StartStage, scope *adapter.Scope) error {
	if stage != adapter.StartStateStart {
		return nil
	}
	wsInbounds.Store(in.tag, in)
	scope.Add(func() error {
		// Only unregister ourselves: a rebuilt box may already
		// have registered its replacement under the same tag.
		wsInbounds.CompareAndDelete(in.tag, in)
		return nil
	})
	return nil
}

// serveWS upgrades one mux request and injects it into the
// protocol inbound. The handler pre-checked the upgrade shape;
// anything that still fails gets the site 404 and a close.
// onClose (origin form) owns the governor slot: it fires when
// the session ends, and on every early failure path here, so
// the slot is neither released at handshake time nor leaked.
func (in *wsInbound) serveWS(w http.ResponseWriter, r *http.Request, e *engine, onClose ...func()) {
	var finishOnce sync.Once
	finish := func() {
		finishOnce.Do(func() {
			for _, f := range onClose {
				if f != nil {
					f()
				}
			}
		})
	}
	// Panic guard (upgrade or NewConnection): close what we
	// hold and return the governor slot, then re-panic for
	// the handler guard. handedOff + finishOnce keep the
	// normal session path from double-releasing.
	var wsConn net.Conn
	handedOff := false
	defer func() {
		if rec := recover(); rec != nil {
			if wsConn != nil {
				_ = wsConn.Close()
			}
			if !handedOff {
				finish()
			}
			panic(rec)
		}
	}()
	var earlyData []byte
	var err error
	// Encoded-length cap before decoding: the design limit is
	// earlyDataMax decoded bytes, so anything longer cannot be
	// a real client and must not buy a large decode allocation.
	maxEncoded := base64.RawURLEncoding.EncodedLen(earlyDataMax)
	if in.earlyHeader == "" {
		if strings.HasPrefix(r.URL.RequestURI(), in.path) {
			suffix := r.URL.RequestURI()[len(in.path):]
			if suffix != "" {
				if len(suffix) > maxEncoded {
					err = fmt.Errorf("early data too large")
				} else {
					earlyData, err = base64.RawURLEncoding.DecodeString(suffix)
				}
			}
		} else {
			err = fmt.Errorf("bad path")
		}
	} else if v := r.Header.Get(in.earlyHeader); v != "" {
		if len(v) > maxEncoded {
			err = fmt.Errorf("early data too large")
		} else {
			earlyData, err = base64.RawURLEncoding.DecodeString(v)
		}
	}
	if err != nil {
		finish()
		w.Header().Set("Connection", "close")
		e.notFound(w)
		return
	}
	var upgraded net.Conn
	upgraded, _, _, err = ws.UpgradeHTTP(r, w)
	wsConn = upgraded
	if err != nil {
		finish()
		// The upgrader hijacks before validating and may
		// already have answered with its own bare error;
		// the returned conn is the only handle left (a
		// second Hijack always fails). Close it or the fd
		// and front slot leak until the peer goes away.
		if wsConn != nil {
			_ = wsConn.Close()
		}
		return
	}
	source := M.ParseSocksaddr(r.RemoteAddr).Unwrap()
	var conn net.Conn = v2raywebsocket.NewConn(wsConn, source, ws.StateServerSide)
	if len(earlyData) > 0 {
		conn = singbufio.NewCachedConn(conn, buf.As(earlyData))
	}
	// Pre-auth deadline: an upgraded connection that stalls
	// anywhere in the protocol handshake (not just before its
	// first byte -- one byte then silence used to clear the
	// old first-byte deadline and hold the slot forever) must
	// not pin a governor slot. NewConnection handshakes
	// synchronously and returns on router handoff, so the
	// deadline clears exactly when authentication completes;
	// early-data connections get the same bound.
	_ = conn.SetReadDeadline(time.Now().Add(30 * time.Second))
	metadata := adapter.InboundContext{Source: source}
	handedOff = true
	defer func() {
		if rec := recover(); rec != nil {
			_ = conn.Close()
			finish()
			panic(rec)
		}
	}()
	in.inner.NewConnection(withHandoff(context.WithoutCancel(r.Context()), conn), conn, metadata,
		func(error) {
			_ = conn.Close()
			finish()
		})
	_ = conn.SetReadDeadline(time.Time{})
}

func buildContext(ctx context.Context) context.Context {
	inReg := inbound.NewRegistry()
	registerWSInbounds(inReg)
	hysteria2.RegisterInbound(inReg)
	outReg := outbound.NewRegistry()
	direct.RegisterOutbound(outReg)
	dnsReg := dns.NewTransportRegistry()
	transport.RegisterUDP(dnsReg)
	transport.RegisterHTTPS(dnsReg)
	dnsLocal.RegisterTransport(dnsReg)
	return box.Context(ctx, inReg, outReg, endpoint.NewRegistry(), dnsReg,
		service.NewRegistry(), certificate.NewRegistry())
}

// ---------- argo ----------

// Tunnel layer: the official cloudflared core, embedded in-process
// as a library and driven through its own CLI command tree, the
// same invocation sbx-native-style launchers use:
//
//	quick:       cloudflared tunnel --edge-ip-version auto
//	             --no-autoupdate --protocol http2 --loglevel info
//	             --url http://127.0.0.1:<vmessPort>
//	fixed token: cloudflared tunnel --edge-ip-version auto
//	             --no-autoupdate --protocol http2 run --token <token>
//	             (no --url: origin ingress lives in the Cloudflare
//	             dashboard, pointed at 127.0.0.1:<vmessPort>)
//	fixed JSON:  cloudflared tunnel --edge-ip-version auto
//	             --config <tunnel.yml> run
//	             (TunnelSecret credentials; yml carries protocol
//	             http2 + ingress hostname -> 127.0.0.1:<vmessPort>)
//
// The one deliberate deviation from the sbx-native template: no
// --logfile boot.log on quick. Their launcher is a separate process
// that must scrape a file; we are in-process and capture the same
// official log stream from stderr directly, so no hostname-bearing
// log file lands on disk.
//
// The tunnel origin is the loopback VMess-WS inbound itself: no
// intermediate HTTP mux / reverse-proxy hop. (The origin mux still
// serves the homepage and subscription on the front door.) Quick
// provisioning, ingress construction, edge registration and
// reconnects are all upstream's own code paths now.
//
// Semantics kept from before: TUNNEL_TOKEN+TUNNEL_DOMAIN paired ->
// fixed; missing/half pair -> quick; a fixed attempt that dies or
// never registers degrades to quick on the next supervisor round
// (and the round after that retries fixed). The third node is
// published only after upstream logs "Registered tunnel
// connection", never on hostname assignment alone.
//
// Upstream logs to stderr via zerolog; we swap os.Stderr for a pipe
// for the duration of the run and parse each line: quick hostname
// capture, registration, failures (incl. 429 for the supervisor's
// long backoff). Lines are never passed through raw: debugf/logf
// redact hostnames and protocol wording.
// tunnelArgs builds the official CLI invocation. jsonForm selects
// the fixed JSON-credentials form (config carries everything);
// fixed selects the token form; otherwise quick. configPath, when
// set on the quick/token forms, is a clearing config that stops
// upstream picking up a leftover default config file or its own
// cached configuration from an earlier JSON-form run.
//
// The quick origin stays 127.0.0.1 (deterministic); the mux
// also binds [::1] so a dashboard-default localhost origin
// for the fixed form reaches it either way.
func (e *engine) tunnelArgs(fixed bool, token, configPath string, jsonForm bool) []string {
	if jsonForm {
		return []string{
			"cloudflared", "tunnel",
			"--edge-ip-version", "auto",
			"--config", configPath, "run",
		}
	}
	args := []string{
		"cloudflared", "tunnel",
		"--edge-ip-version", "auto",
		"--no-autoupdate",
		"--protocol", e.tunnelProtocolFor(fixed),
	}
	if configPath != "" {
		args = append(args, "--config", configPath)
	}
	if fixed {
		return append(args, "run", "--token", token)
	}
	return append(args,
		"--loglevel", "info",
		"--url", fmt.Sprintf("http://127.0.0.1:%d", e.currentArgoPort()))
}

// writeClearingTunnelConfig materializes a config that explicitly
// clears every field a JSON-form run or a leftover default config
// could have planted in upstream's package-level configuration
// cache (tunnel id, ingress, credentials file). Used only when a
// default config file exists on disk or a JSON-form run already
// happened in this process; the normal quick/token path passes
// no --config at all, exactly like the template.
func (e *engine) writeClearingTunnelConfig(fixed bool) (configPath string, cleanup func(), err error) {
	dir, err := os.MkdirTemp("", currentLogPrefix()+"-cache-")
	if err != nil {
		return "", nil, fmt.Errorf("uplink configuration unavailable")
	}
	cleanup = func() { _ = os.RemoveAll(dir) }
	configPath = filepath.Join(dir, "tunnel.yml")
	body := "tunnel: \"\"\ncredentials-file: \"\"\nprotocol: " + e.tunnelProtocolFor(fixed) + "\nno-autoupdate: true\ningress: []\n"
	if err := os.WriteFile(configPath, []byte(body), 0o600); err != nil {
		// Neutral: the raw OS error carries the temp path
		// into the console tunnel error line.
		cleanup()
		return "", nil, fmt.Errorf("uplink configuration unavailable")
	}
	return configPath, cleanup, nil
}

// isolateTunnelEnv removes every TUNNEL_* variable from the
// process environment for the duration of one connector run and
// returns a restore function. Upstream binds dozens of flags to
// TUNNEL_* env vars (TUNNEL_HOSTNAME, TUNNEL_NAME, TUNNEL_URL,
// TUNNEL_TOKEN, ...); a leftover panel variable would silently
// change the connector's behaviour. Our own TUNNEL_TOKEN /
// TUNNEL_DOMAIN / TUNNEL_ENABLE are already read into locals
// before isolation, and restored afterwards so the next
// supervisor round reads the same values.
func isolateTunnelEnv() (restore func()) {
	saved := map[string]string{}
	for _, kv := range os.Environ() {
		k, v, _ := strings.Cut(kv, "=")
		if strings.HasPrefix(k, "TUNNEL_") {
			saved[k] = v
			_ = os.Unsetenv(k)
		}
	}
	// No restore into the libc environment: our own reads serve
	// from the snapshot, and putting TUNNEL_* back would undo
	// the environ whitelist for the next observer.
	_ = saved
	return func() {}
}

// writeJSONTunnelConfig materializes the TunnelSecret credentials
// form: a credentials JSON plus a tunnel.yml (protocol http2,
// ingress hostname -> loopback VMess inbound), both 0600 in a temp
// dir the caller removes after the run. Nothing secret is logged.
func (e *engine) writeJSONTunnelConfig(credJSON, domain string) (configPath string, cleanup func(), err error) {
	cred, isJSON, ok := parseArgoAuth(credJSON)
	if !isJSON || !ok {
		return "", nil, fmt.Errorf("uplink credentials incomplete")
	}
	if cleanHostCandidate(domain) == "" || domain != cleanHostCandidate(domain) {
		return "", nil, fmt.Errorf("uplink credentials incomplete")
	}
	dir, err := os.MkdirTemp("", currentLogPrefix()+"-cache-")
	if err != nil {
		return "", nil, fmt.Errorf("uplink configuration unavailable")
	}
	cleanup = func() { _ = os.RemoveAll(dir) }
	credPath := filepath.Join(dir, "credentials.json")
	// Canonical re-marshal of the parsed credential, never the
	// raw pasted text: unknown fields, duplicate keys and
	// formatting quirks from the paste do not reach disk, and
	// what the connector reads is exactly what was validated.
	canonical, merr := json.Marshal(cred)
	if merr != nil {
		cleanup()
		return "", nil, fmt.Errorf("uplink credentials incomplete")
	}
	if err := os.WriteFile(credPath, canonical, 0o600); err != nil {
		cleanup()
		return "", nil, fmt.Errorf("uplink configuration unavailable")
	}
	// Every interpolated value is validated above (UUID
	// TunnelID, cleaned domain, our own temp path, whitelisted
	// protocol); quoting is the second belt so no value can
	// break out of its YAML scalar.
	yml := fmt.Sprintf("tunnel: %s\ncredentials-file: %s\nprotocol: %s\nno-autoupdate: true\ningress:\n  - hostname: %s\n    service: http://127.0.0.1:%d\n  - service: http_status:404\n",
		strconv.Quote(cred.TunnelID), strconv.Quote(credPath),
		e.tunnelProtocolFor(true), strconv.Quote(domain), e.currentArgoPort())
	configPath = filepath.Join(dir, "tunnel.yml")
	if err := os.WriteFile(configPath, []byte(yml), 0o600); err != nil {
		cleanup()
		return "", nil, fmt.Errorf("uplink configuration unavailable")
	}
	return configPath, cleanup, nil
}

// parseTunnelLocation extracts the edge data-center code from a
// Registered line, or "" when absent/malformed.
var connIndexRe = regexp.MustCompile(`(?:^|\s)connIndex=(\d+)(?:\s|$)`)

func parseConnIndex(line string) (int, bool) {
	m := connIndexRe.FindStringSubmatch(line)
	if m == nil {
		return 0, false
	}
	n, err := strconv.Atoi(m[1])
	return n, err == nil && n <= 255
}

func parseTunnelLocation(line string) string {
	m := tunnelLocationRe.FindStringSubmatch(line)
	if m == nil {
		return ""
	}
	return m[1]
}

// addTunnelLocationLocked records one registration point.
// Caller holds e.mu. Location changes never publish nodes or
// notify: they only feed the console state line.
func (e *engine) addTunnelLocationLocked(loc string) {
	if loc == "" {
		return
	}
	if e.tunnelLocations == nil {
		e.tunnelLocations = map[string]bool{}
	}
	e.tunnelLocations[loc] = true
}

// clearTunnelLocationsLocked drops every recorded registration
// point. Caller holds e.mu.
func (e *engine) clearTunnelLocationsLocked() {
	e.tunnelLocations = nil
}

// tunnelLocationsList returns the sorted registration points
// for the console state (empty slice, never nil).
func (e *engine) tunnelLocationsList() []string {
	e.mu.Lock()
	defer e.mu.Unlock()
	out := make([]string, 0, len(e.tunnelLocations))
	for loc := range e.tunnelLocations {
		out = append(out, loc)
	}
	sort.Strings(out)
	return out
}

// handleTunnelLogLine folds one upstream connector log line into
// engine state. registered reports whether this line confirmed a
// registered edge connection.
func (e *engine) handleTunnelLogLine(line string) (registered bool) {
	e.mu.Lock()
	epoch := e.tunnelEpoch
	e.mu.Unlock()
	return e.handleTunnelLogLineEpoch(line, epoch)
}

// handleTunnelLogLineEpoch drops lines from a superseded
// connector round: after a restart/disable/settings change
// bumps the epoch, a late Registered/hostname line from the
// old round must not resurrect withdrawn tunnel nodes. The
// epoch is rechecked under the lock at every state mutation:
// checking once up front is a TOCTOU -- a restart landing
// between the check and a branch lock would let the stale
// line resurrect what the restart just withdrew.
func (e *engine) handleTunnelLogLineEpoch(line string, epoch uint64) (registered bool) {
	e.mu.Lock()
	stale := epoch != e.tunnelEpoch
	e.mu.Unlock()
	if stale {
		return false
	}
	if host := quickURLRe.FindString(line); host != "" {
		e.mu.Lock()
		if epoch != e.tunnelEpoch {
			e.mu.Unlock()
			return false
		}
		changed := e.tunnelDomain != host
		if changed {
			e.tunnelDomain = host // published only after registration
			debugf("remote host assigned (unpublished until ready)")
		}
		// Registration may beat the hostname banner: if already
		// up, promote the late hostname now instead of waiting
		// for a reconnect that may never come. A new hostname
		// is unverified until its own data plane answers.
		promote := e.tunnelUp && e.tunnelHost != host && e.tunnelLiveLocked() > 0
		var vh string
		var ve uint64
		spawnVerify := false
		if promote {
			e.tunnelHost = host
			e.tunnelVerified = false
			e.tunnelVerifyKey = ""
			vh, ve, spawnVerify = e.maybeVerifyTunnelLocked()
		}
		e.mu.Unlock()
		if spawnVerify {
			spawn("remote-verify", func() { e.verifyTunnel(vh, ve) })
		}
		if promote {
			e.publishNodes()
		}
	}
	switch {
	case strings.Contains(line, "Registered tunnel connection"):
		e.mu.Lock()
		if epoch != e.tunnelEpoch {
			e.mu.Unlock()
			return false
		}
		wasUp, prevHost := e.tunnelUp, e.tunnelHost
		if idx, ok := parseConnIndex(line); ok {
			if e.tunnelConnMask == nil {
				e.tunnelConnMask = map[int]bool{}
			}
			e.tunnelConnMask[idx] = true
		} else if e.tunnelConnAnon < 8 {
			// Counted, capped: anonymous registrations must
			// be drainable by anonymous disconnects, and a
			// log-format surprise must not inflate forever.
			e.tunnelConnAnon++
		}
		e.tunnelUp = true
		e.tunnelErr = ""
		e.addTunnelLocationLocked(parseTunnelLocation(line))
		if e.tunnelDomain != "" {
			if e.tunnelHost != e.tunnelDomain {
				e.tunnelVerified = false
				e.tunnelVerifyKey = ""
			}
			e.tunnelHost = e.tunnelDomain
		}
		hostChanged := e.tunnelHost != prevHost
		vh, ve, spawnVerify := e.maybeVerifyTunnelLocked()
		e.mu.Unlock()
		if spawnVerify {
			spawn("remote-verify", func() { e.verifyTunnel(vh, ve) })
		}
		if !wasUp || hostChanged {
			// Publishes direct nodes/notes immediately; the
			// tunnel trio joins only once verified (the
			// verify goroutine republishes then).
			e.publishNodes()
		}
		return true
	case strings.Contains(line, "Connection terminated") ||
		strings.Contains(line, "Failed to serve tunnel connection"):
		// One edge connection died. Counting is exact: an
		// indexed death removes that index (or one anonymous
		// slot when the index was never counted), an
		// unindexed death removes one anonymous slot or, when
		// none are anonymous, one indexed slot -- so a true
		// all-down in either log shape drains to zero and
		// withdraws, while a single death among several live
		// connections never flaps the published nodes.
		e.mu.Lock()
		if epoch != e.tunnelEpoch {
			e.mu.Unlock()
			return false
		}
		wasUp := e.tunnelUp
		if idx, ok := parseConnIndex(line); ok {
			if e.tunnelConnMask[idx] {
				delete(e.tunnelConnMask, idx)
			} else if e.tunnelConnAnon > 0 {
				e.tunnelConnAnon--
			}
		} else if e.tunnelConnAnon > 0 {
			e.tunnelConnAnon--
		} else {
			for idx := range e.tunnelConnMask {
				delete(e.tunnelConnMask, idx)
				break
			}
		}
		if e.tunnelLiveLocked() > 0 {
			if strings.Contains(line, "429") {
				e.tunnelErr = e.redactTunnelLocked(line)
			}
			e.mu.Unlock()
			return false
		}
		if !e.tunnelProbeOnLocked() && e.tunnelHost != "" {
			// Guard off (hands-off default): every edge
			// connection dropping is the official
			// connector's to heal by reconnecting under
			// the same hostname. Keep the published
			// nodes instead of flapping the subscription
			// and TG notice on each reconnect; only the
			// error is recorded for the console.
			e.tunnelUp, e.tunnelVerified = true, true
			e.tunnelErr = e.redactTunnelLocked(line)
			e.clearTunnelLocationsLocked() // console must not show stale points
			e.mu.Unlock()
			return false
		}
		e.withdrawTunnelLocked()
		e.tunnelErr = e.redactTunnelLocked(line)
		e.mu.Unlock()
		if wasUp {
			e.publishNodes()
		}
	case strings.Contains(line, "failed to connect to the edge") ||
		strings.Contains(line, "Unable to establish connection"):
		// A dial that never landed is not a live connection
		// dying: record the error, never drain the count.
		// If nothing is live the tunnel is simply not up yet;
		// the supervisor deadline and probe loop own recovery.
		e.mu.Lock()
		if epoch != e.tunnelEpoch {
			e.mu.Unlock()
			return false
		}
		if e.tunnelErr == "" || strings.Contains(line, "429") {
			e.tunnelErr = e.redactTunnelLocked(line)
		}
		e.mu.Unlock()
	case strings.Contains(line, "429") || strings.Contains(line, "Too Many Requests") ||
		strings.Contains(line, "ERR"):
		e.mu.Lock()
		if epoch != e.tunnelEpoch {
			e.mu.Unlock()
			return false
		}
		if e.tunnelErr == "" || strings.Contains(line, "429") {
			e.tunnelErr = e.redactTunnelLocked(line)
		}
		throttle := time.Since(e.lastProblemLog) < 5*time.Minute
		if !throttle {
			e.lastProblemLog = time.Now()
		}
		e.mu.Unlock()
		if !throttle {
			logf("site: remote connection unavailable, retrying")
		}
	}
	return false
}

// resetTunnelMetricsRegistry swaps in a fresh Prometheus
// registry before every connector round after the first.
// Upstream registers per-run collectors (origins DNS metrics
// in configuration, datagram metrics in the supervisor) with
// MustRegister on the default registry and never unregisters
// them: it assumes one run per process. Our supervisor runs
// the connector repeatedly in-process (protocol switch,
// manual restart, reconnect), so the second round panicked
// with "duplicate metrics collector registration attempted"
// and the tunnel could never come back until process restart.
// Init/Once-registered collectors stay on the first registry
// and simply stop being gathered; nothing here serves or
// reads the metrics endpoint. Sequential supervisor rounds
// only: the previous run (and its metrics listener) has
// fully returned before the next reset.
var tunnelMetricsResetDone bool

func resetTunnelMetricsRegistry() {
	if !tunnelMetricsResetDone {
		tunnelMetricsResetDone = true
		return
	}
	reg := prometheus.NewRegistry()
	prometheus.DefaultRegisterer = reg
	prometheus.DefaultGatherer = reg
}

// tunnelCfgFingerprint identifies one tunnel configuration
// (credentials, domain, protocol, origin port) without
// exposing any of it.
func tunnelCfgFingerprint(token, domain, proto string, argoPort int, fixed bool) string {
	form := "quick"
	if fixed {
		form = "fixed"
	}
	sum := sha256.Sum256([]byte(token + "\x00" + domain + "\x00" + form + "\x00" +
		proto + "\x00" + strconv.Itoa(argoPort)))
	return fmt.Sprintf("%x", sum[:8])
}

// shouldMarkFixedFailed is the degrade decision for a fixed
// round that ended: only a genuine failure to register counts.
// A manual/save restart that cut the round short, and a round
// that registered then later died, never degrade.
func shouldMarkFixedFailed(fixed, everRegistered, manualRestart bool) bool {
	return fixed && !everRegistered && !manualRestart
}

// nextFixedRetry doubles the degraded fixed tunnel's retry
// wait: 5m, 10m, 20m, 40m, then hourly. A fixed pair that
// recovers (edge blip, credential fixed upstream) is retried
// without a settings save; each retry interrupts the quick
// tunnel for the attempt, so the wait backs off hard.
func nextFixedRetry(prev time.Duration) time.Duration {
	switch {
	case prev < 5*time.Minute/2:
		return 5 * time.Minute
	case prev >= 30*time.Minute:
		return time.Hour
	}
	return prev * 2
}

// markFixedFailedLocked records degrade and grows retry delay
// for every failure shape, config-write included. Caller holds mu.
func (e *engine) markFixedFailedLocked(fp string) {
	e.fixedFailed, e.fixedFailedFP = true, fp
	e.fixedRetryDelay = nextFixedRetry(e.fixedRetryDelay)
	// Absolute deadline from the degrade moment: each quick
	// round used to restart the full timer, so quick rounds
	// dying faster than the delay postponed the fixed retry
	// forever.
	e.fixedRetryAt = time.Now().Add(e.fixedRetryDelay)
}

// fixedRetryWaitLocked is how long a degraded round still
// waits before the fixed pair is retried; <=0 means due now.
// Caller holds mu.
func (e *engine) fixedRetryWaitLocked(now time.Time) time.Duration {
	if e.fixedRetryAt.IsZero() {
		if e.fixedRetryDelay > 0 {
			return e.fixedRetryDelay
		}
		return nextFixedRetry(0)
	}
	return time.Until(e.fixedRetryAt)
}

func (e *engine) runTunnel() (manualRestart, everRegistered bool) {
	e.mu.Lock()
	startGen := e.tunnelRestartGen
	e.mu.Unlock()
	token := e.cfg("argo_auth")
	domain := cleanHostCandidate(e.cfg("argo_domain"))
	paired := token != "" && domain != "" && !isTryCloudflareHost(domain)
	protoQuick, protoFixed := e.tunnelProtocolFor(false), e.tunnelProtocolFor(true)
	argoPort := e.currentArgoPort()
	// The fixed pair's fingerprint: a degrade recorded against
	// one token/domain/protocol/port must not block a changed
	// pair, and must keep blocking the same dead pair instead
	// of alternating fixed/quick rounds forever.
	fixedFP := tunnelCfgFingerprint(token, domain, protoFixed, argoPort, true)
	e.mu.Lock()
	e.tunnelEpoch++
	epoch := e.tunnelEpoch
	if e.fixedFailed && e.fixedFailedFP != fixedFP {
		e.fixedFailed, e.fixedFailedFP = false, ""
		e.fixedRetryDelay = 0
		e.fixedRetryAt = time.Time{}
	}
	if e.fixedFailed && e.fixedFailedFP == fixedFP &&
		!e.fixedRetryAt.IsZero() && !time.Now().Before(e.fixedRetryAt) {
		// Deadline reached between quick rounds: this round
		// is the fixed retry, not another quick round with a
		// fresh timer.
		e.fixedFailed = false
	}
	fixed := paired && !e.fixedFailed
	e.tunnelFixed = fixed
	e.tunnelErr = "" // a stale 429 must not stretch later backoffs
	var retryAfter time.Duration
	if paired && !fixed {
		retryAfter = e.fixedRetryWaitLocked(time.Now())
		if retryAfter <= 0 {
			retryAfter = time.Second
		}
	}
	hadLive := e.tunnelUp || e.tunnelHost != ""
	proto := protoQuick
	if fixed {
		proto = protoFixed
	}
	fp := tunnelCfgFingerprint(token, domain, proto, argoPort, fixed)
	sameCfg := fp == e.tunnelCfgFP
	// Guard off + same config: keep the published hostname
	// across this registration round until a new hostname
	// is promoted, instead of withdrawing the trio while
	// the official connector re-registers. A config change
	// (settings save clears the host first) or strict mode
	// keeps the old withdraw-first behaviour.
	keepPublished := !e.tunnelProbeOnLocked() && sameCfg && e.tunnelHost != ""
	if keepPublished {
		e.keepPublishedLocked()
	} else {
		e.withdrawTunnelLocked()
		e.tunnelDomain = ""
		e.tunnelHost = ""
		if fixed {
			e.tunnelDomain = domain // published only after registration
		}
	}
	e.tunnelCfgFP = fp
	e.mu.Unlock()
	if hadLive && !keepPublished {
		// Withdraw the previous round's tunnel nodes promptly;
		// the TG ready gate holds any notice until re-registered.
		e.publishNodes()
	}
	configPath := ""
	jsonForm := false
	if _, isJSON, _ := parseArgoAuth(token); fixed && isJSON {
		var cleanup func()
		var err error
		configPath, cleanup, err = e.writeJSONTunnelConfig(token, domain)
		if err != nil {
			e.mu.Lock()
			e.tunnelErr = e.redactTunnelLocked(err.Error())
			e.markFixedFailedLocked(fixedFP)
			e.mu.Unlock()
			logf("site: remote connection unavailable, retrying")
			return false, false
		}
		defer cleanup()
		jsonForm = true
		e.mu.Lock()
		e.jsonConfigUsed = true
		e.mu.Unlock()
	}
	// Upstream caches its parsed configuration in a package-level
	// global and, without an explicit --config, picks up any
	// leftover default config file (~/.cloudflared/config.yml and
	// friends). Reset the cache every round; when a default file
	// exists or a JSON-form run already populated the cache, pass
	// an explicit clearing config so no stale tunnel id / ingress
	// / credentials file leaks into this round.
	*cfconfig.GetConfiguration() = cfconfig.Configuration{}
	if !jsonForm {
		e.mu.Lock()
		usedJSON := e.jsonConfigUsed
		e.mu.Unlock()
		if usedJSON || cfconfig.FindDefaultConfigPath() != "" {
			var cleanup func()
			var err error
			configPath, cleanup, err = e.writeClearingTunnelConfig(fixed)
			if err != nil {
				e.mu.Lock()
				e.tunnelErr = e.redactTunnelLocked(err.Error())
				if fixed {
					e.markFixedFailedLocked(fixedFP)
				}
				e.mu.Unlock()
				logf("site: remote connection unavailable, retrying")
				return
			}
			defer cleanup()
		}
	}
	args := e.tunnelArgs(fixed, token, configPath, jsonForm)
	debugf("remote start fixed=%v json=%v origin port=%d", fixed, jsonForm, e.currentArgoPort())
	// Keep leftover TUNNEL_* panel variables out of upstream's
	// flag parsing for this run (restored for the next round).
	defer isolateTunnelEnv()()

	resetTunnelMetricsRegistry()
	grace := make(chan struct{})
	cftunnel.Init(cliutil.GetBuildInfo("", "DEV"), grace)
	app := &cli.App{
		Name:     "cloudflared",
		Flags:    cftunnel.Flags(),
		Commands: cftunnel.Commands(),
		// Upstream writes its own usage/errors to stderr, which we
		// capture below; keep cli from also printing them.
		ExitErrHandler: func(*cli.Context, error) {},
	}

	// Capture upstream stderr (zerolog console writer binds
	// os.Stderr when the logger is created inside the run).
	r, w, err := os.Pipe()
	if err != nil {
		e.mu.Lock()
		e.tunnelErr = "uplink unavailable"
		e.mu.Unlock()
		logf("site: remote connection unavailable, retrying")
		return false, false
	}
	oldStderr := os.Stderr
	os.Stderr = w
	registered := make(chan struct{}, 1)
	scanDone := make(chan struct{})
	spawn("remote-scan", func() {
		defer close(scanDone)
		br := bufio.NewReaderSize(r, 64*1024)
		for {
			line, err := readBoundedLine(br, 64<<10)
			if trimmed := strings.TrimRight(line, "\r\n"); isDiagLine(trimmed) {
				recordDiagLine(trimmed)
			}
			if line != "" && e.handleTunnelLogLineEpoch(strings.TrimRight(line, "\r\n"), epoch) {
				select {
				case registered <- struct{}{}:
				default:
				}
			}
			if err != nil {
				return
			}
		}
	})

	runErr := make(chan error, 1)
	spawn("remote-run", func() {
		defer func() {
			if rec := recover(); rec != nil {
				recordDiagLine(fmt.Sprintf("recovered panic in remote run: %v", rec))
				runErr <- fmt.Errorf("uplink run failed")
			}
		}()
		runErr <- app.Run(args)
	})

	// Upstream retries internally forever, so an attempt that never
	// registers must be cut off here or the supervisor (and the
	// fixed->quick degradation) would never get a turn.
	registerDeadline := time.NewTimer(120 * time.Second)
	var errRun error
	// While degraded to a quick tunnel, end this round after
	// a while and try the fixed pair again. nil = never.
	var retryFixed <-chan time.Time
	if retryAfter > 0 {
		t := time.NewTimer(retryAfter)
		defer t.Stop()
		retryFixed = t.C
	}
	// everRegistered is the named return.
loop:
	for {
		select {
		case errRun = <-runErr:
			break loop
		case <-registered:
			everRegistered = true
			registerDeadline.Stop()
		case <-registerDeadline.C:
			debugf("remote: not ready within 120s, restarting attempt fixed=%v", fixed)
			close(grace)
			errRun = <-runErr
			if errRun == nil {
				errRun = fmt.Errorf("uplink registration timeout")
			}
			break loop
		case <-retryFixed:
			e.mu.Lock()
			e.fixedFailed = false // keep FP and delay for backoff
			e.mu.Unlock()
			manualRestart = true // restart now, no supervisor backoff
			close(grace)
			errRun = <-runErr
			break loop
		case <-e.quit:
			close(grace)
			errRun = <-runErr
			break loop
		case gen := <-e.tunnelRestart:
			if gen <= startGen {
				// Stale signal from before this run started
				// (e.g. queued during the previous restart):
				// this run already uses current settings.
				continue loop
			}
			manualRestart = true
			close(grace)
			errRun = <-runErr
			break loop
		}
	}
	registerDeadline.Stop()
	os.Stderr = oldStderr
	_ = w.Close()
	<-scanDone
	_ = r.Close()

	select {
	case <-e.quit:
		return manualRestart, everRegistered
	default:
	}
	if errRun != nil {
		e.mu.Lock()
		if e.tunnelErr == "" {
			e.tunnelErr = e.redactTunnelLocked(errRun.Error())
		}
		e.mu.Unlock()
		logf("site: remote connection unavailable, retrying")
	}
	if shouldMarkFixedFailed(fixed, everRegistered, manualRestart) {
		// Fixed pair configured but never came up and nobody
		// asked for this restart: degrade to a quick tunnel
		// until the pair's fingerprint changes, instead of
		// looping on a dead fixed registration forever. A
		// manual/save restart before registration is not a
		// failure and must not degrade the next round.
		e.mu.Lock()
		e.markFixedFailedLocked(fixedFP)
		e.mu.Unlock()
	} else if fixed && everRegistered {
		e.mu.Lock()
		e.fixedFailed, e.fixedFailedFP = false, ""
		e.fixedRetryDelay = 0
		e.fixedRetryAt = time.Time{}
		e.mu.Unlock()
	}
	return manualRestart, everRegistered
}

// ---------- nodes / subscription ----------

// publishSnapshot is the single source every published surface
// (nodes, subscription, owner file, TG text, console state) is
// built from, so one notice can never mix two moments' state.
type publishSnapshot struct {
	nodeHost  string
	nodeReady bool
	tunnelOn  bool
	tunnelUp  bool // registered and data-plane verified
	// tunnelRegistered is the raw registration claim, for the
	// console line only; it never gates publishing.
	tunnelRegistered bool
	coreHealthy      bool
	tunnelHost       string
	publishPort      int
	subPath          string
	prefix           string
	country          string
	// countryPending: no hand prefix, country not settled yet and
	// the bounded wait has not expired; TG/subscription hold for it.
	countryPending bool
	// eff/earlyData are resolved from the same captured
	// settings pair under the same lock hold as every field
	// above, so nodeParams never re-reads a newer config than
	// the snapshot it renders. effSet distinguishes a real
	// snapshot from a hand-built one (tests), which resolves
	// effective config on demand as before.
	eff       effectiveConfig
	effSet    bool
	earlyData bool
}

// hostPort formats host:port with IPv6 brackets where needed,
// for URLs and node links (a bare IPv6 host makes both
// unparseable).
func hostPort(host string, port int) string {
	return net.JoinHostPort(host, strconv.Itoa(port))
}

func bracketHost(host string) string {
	if strings.Contains(host, ":") && !strings.HasPrefix(host, "[") {
		return "[" + host + "]"
	}
	return host
}

// cleanPrefix strips characters that would break a node link
// fragment or forge extra subscription lines, whatever layer
// the prefix came from.
func cleanPrefix(v string) string {
	var b []rune
	for _, r := range strings.TrimSpace(v) {
		if r < 0x20 || r == 0x7f || strings.ContainsRune(" \t&#?/\\", r) {
			continue
		}
		b = append(b, r)
		if len(b) >= 32 {
			break
		}
	}
	return string(b)
}

// snapshot reads every publish input under ONE e.mu hold:
// settings pair, host/tunnel/core state, country and the
// derived effective config/sub-path/prefix all describe the
// same moment. (It used to resolve sub-path and prefix under
// separate lock holds before the main read, so a console save
// landing between them published a half-old/half-new mix.)
func (e *engine) snapshot() publishSnapshot {
	e.mu.Lock()
	defer e.mu.Unlock()
	saved, launcher := e.saved, e.launcher
	sub := e.subPrefixFrom(saved, launcher)
	cfgPrefix := cleanPrefix(cfgFrom(saved, launcher, "prefix"))
	prefix := cfgPrefix
	if prefix == "" {
		prefix = e.country
	}
	port := e.publishPort
	if port == 0 {
		port = e.port
	}
	return publishSnapshot{
		nodeHost: e.nodeHost, nodeReady: publishableHost(e.nodeHost) && e.coreHealthy,
		// tunnelUp in a snapshot means publishable: registered
		// AND data-plane verified (or probe disabled, which
		// sets verified at registration). Raw registration is
		// console-only via tunnelRegistered.
		tunnelOn: e.tunnelEnabledLocked(), tunnelUp: e.tunnelUp && e.tunnelVerified && e.coreHealthy,
		tunnelRegistered: e.tunnelUp, coreHealthy: e.coreHealthy,
		tunnelHost: e.tunnelHost, publishPort: port,
		subPath: sub, prefix: prefix, country: e.country,
		countryPending: cfgPrefix == "" && e.country == "" &&
			!e.countrySettled && !e.countryDeadline.IsZero() &&
			time.Now().Before(e.countryDeadline),
		eff: effectiveFrom(saved, launcher), effSet: true,
		earlyData: e.earlyData,
	}
}

// tgReady is the notice gate: direct host confirmed public, and
// when the tunnel is enabled it must be registered with a host.
func (s publishSnapshot) tgReady() bool {
	if s.countryPending {
		return false
	}
	if !s.nodeReady {
		return false
	}
	if s.tunnelOn && !(s.tunnelUp && s.tunnelHost != "") {
		return false
	}
	return true
}

func (e *engine) nodes() []string { return e.nodesFrom(e.snapshot()) }

// publishBundle is one computation of everything a publish
// moment ships: snapshot, node parameters and links are
// captured together, and the Clash form renders from the same
// parameters. Notes file, TG notice, subscription and console
// consume the bundle instead of each re-reading live state, so
// concurrent saves/registrations cannot make the faces
// disagree with each other.
type publishBundle struct {
	snap   publishSnapshot
	params nodeParams
	links  []string
}

func (e *engine) bundle() publishBundle {
	s := e.snapshot()
	p := e.nodeParams(s)
	return publishBundle{snap: s, params: p, links: e.nodesFromParams(p)}
}

func (e *engine) clashOf(b publishBundle) string { return e.clashFromParams(b.params) }

// fingerprint identifies everything a publish moment ships:
// snapshot gates/hosts, the effective parameters the links
// were rendered from, and the links themselves. publishNodes
// re-checks it immediately before writing/announcing; a
// mismatch means state moved during rendering and the bundle
// is recomputed instead of shipping a stale mix.
func (b publishBundle) fingerprint() [32]byte {
	h := sha256.New()
	s := b.snap
	fmt.Fprintf(h, "%s|%v|%v|%v|%v|%s|%d|%s|%s|%s|%v|%v\n",
		s.nodeHost, s.nodeReady, s.tunnelOn, s.tunnelUp,
		s.coreHealthy, s.tunnelHost, s.publishPort, s.subPath,
		s.prefix, s.country, s.countryPending, s.earlyData)
	fmt.Fprintf(h, "%s|%s|%d|%d|%s|%s|%s\n", b.params.sni,
		b.params.fp, b.params.hy2Up, b.params.hy2Down,
		b.params.ed, b.params.hy2Pin, b.params.hy2Obfs)
	for _, f := range b.params.fronts {
		fmt.Fprintf(h, "%s:%d\n", f.host, f.port)
	}
	for _, l := range b.links {
		h.Write([]byte(l))
		h.Write([]byte{0})
	}
	var out [32]byte
	copy(out[:], h.Sum(nil))
	return out
}

// nodesFrom applies the per-node publish gate: direct nodes only
// with a confirmed public host, tunnel nodes only while the
// connector is registered. Nothing placeholder-shaped ever ships.
// nodeParams is the single parameter source for every published
// node format (share links and the Clash subscription alike), so
// the two can never drift apart.
type nodeParams struct {
	snap      publishSnapshot
	sni       string
	fp        string
	hy2Up     int
	hy2Down   int
	front     string
	frontPort int
	fronts    []frontEntry
	ed        string
	hy2Pin    string
	hy2Obfs   string
}

// certFingerprint is the official HY2 pinSHA256 value: SHA-256
// of the certificate DER, colon-separated uppercase hex. It is
// derived from the live state certificate on every publish, so
// a regenerated certificate refreshes the pin in the same
// snapshot (manual: identity/pin refresh linkage). Empty when
// the PEM does not decode; callers then ship insecure only
// rather than a wrong pin.
func certFingerprint(certPEM string) string {
	block, _ := pem.Decode([]byte(certPEM))
	if block == nil || block.Type != "CERTIFICATE" || len(block.Bytes) == 0 {
		return ""
	}
	// The pin must name a real leaf certificate, not any PEM
	// blob that happens to sit in the field (a key block or
	// truncated DER would otherwise pin garbage clients can
	// never match).
	if _, err := x509.ParseCertificate(block.Bytes); err != nil {
		return ""
	}
	sum := sha256.Sum256(block.Bytes)
	parts := make([]string, len(sum))
	for i, b := range sum {
		parts[i] = fmt.Sprintf("%02X", b)
	}
	return strings.Join(parts, ":")
}

func (p nodeParams) name(n string) string {
	if p.snap.prefix != "" {
		return p.snap.prefix + "-" + n
	}
	return n
}

// linkName is the share-link fragment form of name(): percent-
// escaped so a prefix containing % (or other fragment-hostile
// bytes) round-trips through client URL parsing instead of
// being decoded into a different node name. JSON/YAML name
// fields keep the raw name; only fragments escape.
func (p nodeParams) linkName(n string) string {
	return url.PathEscape(p.name(n))
}

func (e *engine) nodeParams(s publishSnapshot) nodeParams {
	// Same effective config the snapshot captured; only a
	// hand-built snapshot (no eff) resolves fresh.
	eff := s.eff
	earlyData := s.earlyData
	if !s.effSet {
		eff = e.effective()
		e.mu.Lock()
		earlyData = e.earlyData
		e.mu.Unlock()
	}
	sni := eff.SNI
	up, down := eff.HY2ClientUp, eff.HY2ClientDown
	fronts := eff.Fronts
	front, frontPort := fronts[0].host, fronts[0].port
	ed := ""
	if earlyData {
		ed = fmt.Sprintf("?ed=%d", earlyDataMax)
	}
	return nodeParams{snap: s, sni: sni, fp: eff.FP, hy2Up: up, hy2Down: down,
		front: front, frontPort: frontPort, fronts: fronts, ed: ed,
		hy2Pin: certFingerprint(e.st.CertPEM), hy2Obfs: eff.HY2Obfs}
}

// nodesFrom applies the per-node publish gate: direct nodes only
// with a confirmed public host, tunnel nodes only while the
// connector is registered. Nothing placeholder-shaped ever ships.
func (e *engine) nodesFrom(s publishSnapshot) []string {
	return e.nodesFromParams(e.nodeParams(s))
}

func (e *engine) nodesFromParams(p nodeParams) []string {
	s := p.snap
	st := e.st
	name := p.name
	sni := p.sni
	// HY2 bandwidth is client-perspective everywhere the user
	// sees it: console hy2_up = client upload = link upmbps
	// (NekoBox max up), hy2_down = client download = link
	// downmbps (NekoBox max down). No swap here; the only
	// crossing is at the server inbound above. Only configured
	// sides ship; explicit 0 turns a side off.
	// Both alias spellings ship: upmbps/downmbps (sing-box
	// style) and up/down (mihomo-family importers). Note
	// NekoBox's hysteria2:// parser reads neither spelling
	// (commented out upstream); its Clash YAML parser does
	// read up/down, which is what the Clash subscription is
	// for. A side that is off ships neither spelling.
	hy2bw := ""
	if p.hy2Pin != "" {
		// Official pin spelling; clients that read it verify
		// the self-signed cert instead of trusting blindly.
		hy2bw += "&pinSHA256=" + url.QueryEscape(p.hy2Pin)
	}
	if p.hy2Up > 0 {
		hy2bw += fmt.Sprintf("&upmbps=%d&up=%d", p.hy2Up, p.hy2Up)
	}
	if p.hy2Down > 0 {
		hy2bw += fmt.Sprintf("&downmbps=%d&down=%d", p.hy2Down, p.hy2Down)
	}
	if p.hy2Obfs != "" {
		hy2bw += "&obfs=salamander&obfs-password=" + url.QueryEscape(p.hy2Obfs)
	}
	links := []string{}
	if s.nodeReady {
		links = append(links,
			fmt.Sprintf("vless://%s@%s?encryption=none&flow=xtls-rprx-vision&security=reality&sni=%s&fp=%s&pbk=%s&sid=%s&type=tcp#%s",
				st.UUID, hostPort(s.nodeHost, s.publishPort), sni, p.fp, st.PublicKey, st.ShortID, p.linkName("REALITY")),
			fmt.Sprintf("hysteria2://%s@%s?sni=%s&insecure=1%s#%s",
				st.UUID, hostPort(s.nodeHost, s.publishPort), sni, hy2bw, p.linkName("Hysteria2")),
		)
	}
	if s.tunnelHost != "" && s.tunnelUp {
		host := s.tunnelHost
		ed := p.ed
		q := func(path string) string {
			v := url.Values{
				"security": {"tls"}, "sni": {host}, "fp": {p.fp},
				"alpn": {"http/1.1"}, "type": {"ws"}, "host": {host},
				"path": {path + ed},
			}
			return v.Encode()
		}
		// Owner-side small-N: one Argo trio per preferred entry,
		// first trio keeps the legacy names, later trios are
		// suffixed -2, -3, ... so clients can fail over by hand.
		for i, fe := range p.fronts {
			sfx := ""
			if i > 0 {
				sfx = "-" + strconv.Itoa(i+1)
			}
			vmessJSON, _ := json.Marshal(map[string]any{
				"v": "2", "ps": name("Argo-VMess" + sfx), "add": fe.host, "port": strconv.Itoa(fe.port),
				"id": st.UUID, "aid": "0", "scy": "auto", "net": "ws",
				"type": "none", "host": host, "path": e.wsPath(0) + ed,
				"tls": "tls", "sni": host, "alpn": "http/1.1", "fp": p.fp,
			})
			links = append(links, "vmess://"+base64.StdEncoding.EncodeToString(vmessJSON))
			links = append(links,
				fmt.Sprintf("vless://%s@%s?encryption=none&%s#%s", st.UUID, hostPort(fe.host, fe.port), q(e.wsPath(1)), p.linkName("Argo-VLESS"+sfx)),
				fmt.Sprintf("trojan://%s@%s?%s#%s", st.UUID, hostPort(fe.host, fe.port), q(e.wsPath(2)), p.linkName("Argo-Trojan"+sfx)),
			)
		}
	}
	return links
}

func (e *engine) subToken() string {
	// SUB_TOKEN env may pin the token segment, but only if it is long
	// and URL-safe enough to stay unguessable; weak values are ignored
	// in favour of the persisted random token.
	if t := strings.TrimSpace(envGet(envSubToken)); validSubToken(t) {
		return t
	}
	return e.st.SubToken
}

func subscriptionFrom(links []string) string {
	return base64.StdEncoding.EncodeToString([]byte(strings.Join(links, "\n")))
}

func (e *engine) subscription() string {
	return subscriptionFrom(e.nodes())
}

// Clash/Mihomo YAML subscription (?format=clash on the same
// subscription path). Exists because NekoBox's hysteria2:// link
// parser ignores bandwidth parameters entirely (commented out in
// its HysteriaFmt.parseHysteria2), while its Clash YAML parser
// (RawUpdater) reads hysteria2 up/down into upload/download Mbps.
// Built from the same nodeParams snapshot as the share links, so
// the two formats can never drift.

// yamlStr quotes a string as a YAML double-quoted scalar. Go's
// %q escaping is a subset YAML accepts for the values shipped
// here (hosts, UUIDs, paths, names); control characters never
// reach this point (prefix/host cleaning upstream).
func yamlStr(v string) string { return strconv.Quote(v) }

func (e *engine) clashFrom(s publishSnapshot) string {
	return e.clashFromParams(e.nodeParams(s))
}

func (e *engine) clashFromParams(p nodeParams) string {
	s := p.snap
	st := e.st
	var b strings.Builder
	// Full mihomo/Clash Meta profile, not a bare proxy-provider
	// list: without proxy-groups+rules Clash Meta imports the
	// nodes but has nothing selectable/routed. NekoBox's Clash
	// parser reads only proxies: and ignores the rest.
	b.WriteString("mode: rule\nproxies:\n")
	var names []string
	proxy := func(lines ...string) {
		if len(lines) > 0 && strings.HasPrefix(lines[0], "name: ") {
			if n, err := strconv.Unquote(strings.TrimPrefix(lines[0], "name: ")); err == nil {
				names = append(names, n)
			}
		}
		for i, ln := range lines {
			if i == 0 {
				b.WriteString("  - " + ln + "\n")
			} else {
				b.WriteString("    " + ln + "\n")
			}
		}
	}
	wsOpts := func(path, host string) []string {
		return []string{
			"network: ws",
			"ws-opts:",
			"  path: " + yamlStr(path+p.ed),
			"  headers:",
			"    Host: " + yamlStr(host),
		}
	}
	if s.nodeReady {
		proxy(
			"name: "+yamlStr(p.name("REALITY")),
			"type: vless",
			"server: "+yamlStr(s.nodeHost),
			fmt.Sprintf("port: %d", s.publishPort),
			"uuid: "+yamlStr(st.UUID),
			"network: tcp",
			"tls: true",
			"udp: true",
			"flow: xtls-rprx-vision",
			"servername: "+yamlStr(p.sni),
			"client-fingerprint: "+yamlStr(p.fp),
			"reality-opts:",
			"  public-key: "+yamlStr(st.PublicKey),
			"  short-id: "+yamlStr(st.ShortID),
		)
		hy2 := []string{
			"name: " + yamlStr(p.name("Hysteria2")),
			"type: hysteria2",
			"server: " + yamlStr(s.nodeHost),
			fmt.Sprintf("port: %d", s.publishPort),
			"password: " + yamlStr(st.UUID),
			"sni: " + yamlStr(p.sni),
			"skip-cert-verify: true",
			"alpn: [h3]",
		}
		// Client-perspective, same direction as the console and
		// the link params. A side that is off (0) is omitted,
		// which importers read as BBR for that side.
		if p.hy2Up > 0 {
			hy2 = append(hy2, fmt.Sprintf("up: %q", fmt.Sprintf("%d Mbps", p.hy2Up)))
		}
		if p.hy2Down > 0 {
			hy2 = append(hy2, fmt.Sprintf("down: %q", fmt.Sprintf("%d Mbps", p.hy2Down)))
		}
		if p.hy2Pin != "" {
			hy2 = append(hy2, "fingerprint: "+yamlStr(p.hy2Pin))
		}
		if p.hy2Obfs != "" {
			hy2 = append(hy2, "obfs: salamander", "obfs-password: "+yamlStr(p.hy2Obfs))
		}
		proxy(hy2...)
	}
	if s.tunnelHost != "" && s.tunnelUp {
		host := s.tunnelHost
		for i, fe := range p.fronts {
			sfx := ""
			if i > 0 {
				sfx = "-" + strconv.Itoa(i+1)
			}
			vmess := []string{
				"name: " + yamlStr(p.name("Argo-VMess"+sfx)),
				"type: vmess",
				"server: " + yamlStr(fe.host),
				fmt.Sprintf("port: %d", fe.port),
				"uuid: " + yamlStr(st.UUID),
				"alterId: 0",
				"cipher: auto",
				"tls: true",
				"udp: true",
				"servername: " + yamlStr(host),
				"client-fingerprint: " + yamlStr(p.fp),
				"alpn: [http/1.1]",
			}
			proxy(append(vmess, wsOpts(e.wsPath(0), host)...)...)
			vless := []string{
				"name: " + yamlStr(p.name("Argo-VLESS"+sfx)),
				"type: vless",
				"server: " + yamlStr(fe.host),
				fmt.Sprintf("port: %d", fe.port),
				"uuid: " + yamlStr(st.UUID),
				"tls: true",
				"udp: true",
				"servername: " + yamlStr(host),
				"client-fingerprint: " + yamlStr(p.fp),
				"alpn: [http/1.1]",
			}
			proxy(append(vless, wsOpts(e.wsPath(1), host)...)...)
			trojan := []string{
				"name: " + yamlStr(p.name("Argo-Trojan"+sfx)),
				"type: trojan",
				"server: " + yamlStr(fe.host),
				fmt.Sprintf("port: %d", fe.port),
				"password: " + yamlStr(st.UUID),
				"sni: " + yamlStr(host),
				"udp: true",
				"client-fingerprint: " + yamlStr(p.fp),
				"alpn: [http/1.1]",
			}
			proxy(append(trojan, wsOpts(e.wsPath(2), host)...)...)
		}
	}
	if len(names) > 0 {
		b.WriteString("proxy-groups:\n  - name: Proxy\n    type: select\n    proxies:\n")
		for _, n := range names {
			b.WriteString("      - " + yamlStr(n) + "\n")
		}
		b.WriteString("      - DIRECT\nrules:\n  - MATCH,Proxy\n")
	}
	return b.String()
}

// subURL is the console copy target for the subscription:
// the full link (direct panel host:port or tunnel entrance),
// never the base64 payload itself — clients import by URL and
// refresh from it. Empty while that entrance is not publishable.
func subURL(s publishSnapshot, tunnel bool) string {
	if tunnel {
		if s.tunnelHost == "" || !s.tunnelUp {
			return ""
		}
		return "https://" + s.tunnelHost + s.subPath
	}
	if !s.nodeReady {
		return ""
	}
	return "http://" + hostPort(s.nodeHost, s.publishPort) + s.subPath
}

// clashSubURL is subURL with the Clash format selector.
func clashSubURL(s publishSnapshot, tunnel bool) string {
	if u := subURL(s, tunnel); u != "" {
		return u + "?format=clash"
	}
	return ""
}

// notesPath is the owner-notes file for this deployment:
// notes-<suffix>.dat, suffix derived from the variant salt.
func (e *engine) notesPath() string {
	return variantFilePath("notes", "dat", e.fileSuffixFor("notes"))
}

func (e *engine) notesFileName() string { return filepath.Base(e.notesPath()) }

// publishNodes writes the currently publishable node links plus
// subscription/console URLs to an owner-only (0600) encoded file
// next to the state file — the panel file manager is the private
// channel. Unready parts are written as address-free pending
// lines, and no password ever lands in the file. Logs only ever
// get a neutral ready line: node links, UUIDs, tunnel host and
// subscription/console paths must never reach stdout/stderr.
func (e *engine) publishNodes() {
	if e == nil || e.stopping() {
		// A stopping engine never writes notes or announces:
		// in-flight publish work must not resurrect owner
		// files or TG notices after stop (or into a fresh
		// engine after stop->start).
		return
	}
	e.publishMu.Lock()
	defer e.publishMu.Unlock()
	// Fingerprint re-check: rendering, the notes write (fsync)
	// and the TG hand-off are not instantaneous, and state can
	// move underneath (registration, console save, country
	// settle). Before shipping, recompute the bundle; on a
	// mismatch discard the stale render and redo, bounded so
	// a flapping state cannot spin here forever -- after the
	// bound the latest bundle ships and the next publish (every
	// state change triggers one) converges.
	bundle := e.bundle()
	for attempt := 0; ; attempt++ {
		s := bundle.snap
		links := bundle.links
		debugf("publish count=%d ready=%v up=%v", len(links), s.nodeReady, s.tunnelUp)
		var b strings.Builder
		b.WriteString("# owner only, do not share\n")
		for _, n := range links {
			b.WriteString(n + "\n")
		}
		if s.nodeReady {
			fmt.Fprintf(&b, "subscription (direct): http://%s%s\n", hostPort(s.nodeHost, s.publishPort), s.subPath)
			fmt.Fprintf(&b, "console (direct): http://%s%s\n", hostPort(s.nodeHost, s.publishPort), consoleBase)
		} else if !publishableHost(s.nodeHost) {
			b.WriteString("# direct address pending (public host not confirmed yet)\n")
		}
		if !s.coreHealthy {
			b.WriteString("# core unhealthy, nodes temporarily withdrawn (self-heal in progress)\n")
		}
		if s.tunnelUp && s.tunnelHost != "" {
			fmt.Fprintf(&b, "subscription (tunnel): https://%s%s\n", s.tunnelHost, s.subPath)
			fmt.Fprintf(&b, "console (tunnel): https://%s%s\n", s.tunnelHost, consoleBase)
		}
		if attempt < 3 {
			if fresh := e.bundle(); fresh.fingerprint() != bundle.fingerprint() {
				bundle = fresh
				continue
			}
		}
		path := e.notesPath()
		contentHash := sha256.Sum256([]byte(b.String()))
		identical := e.lastPublishOK && contentHash == e.lastPublishHash
		if identical {
			if _, err := os.Stat(path); err != nil {
				identical = false
			}
		}
		if !identical {
			if err := writeFileAtomic(path, e.encodeBlobVariantFor("notes", []byte(b.String()))); err != nil {
				// Say so, but still announce readiness / notify below:
				// a notes-file failure must not swallow the notice.
				logf("site: owner notes write failed")
				e.lastPublishOK = false
			} else {
				e.lastPublishHash, e.lastPublishOK = contentHash, true
				// Previous generations and stale suffixed copies never
				// linger once the current notes file is in place.
				_ = os.Remove(filepath.Join(stateDir(), nodesFileName))
				_ = os.Remove(filepath.Join(stateDir(), legacyNodesName))
				_ = os.Remove(filepath.Join(stateDir(), legacyNodesFileName))
				_ = os.Remove(filepath.Join(stateDir(), prevNodesFileName))
				for _, p := range listVariantFiles("notes", "dat") {
					if p != path {
						_ = os.Remove(p)
					}
				}
			}
		}
		// The write above can take an fsync; re-check once more
		// before the ready line / TG notice announce this
		// bundle as current.
		if attempt < 3 {
			if fresh := e.bundle(); fresh.fingerprint() != bundle.fingerprint() {
				bundle = fresh
				continue
			}
		}
		// One ready line, only when everything enabled is actually
		// up: direct host confirmed and, when the remote connection
		// is on, registered. Partial states stay silent instead of
		// announcing ready early, and repeats never re-announce.
		ready := s.nodeReady && (!s.tunnelOn || (s.tunnelUp && s.tunnelHost != ""))
		if ready && !e.readyLogged {
			e.readyLogged = true
			logf("site: ready")
		} else if !ready {
			e.readyLogged = false
		}
		e.tgNotifyBundle(false, bundle)
		return
	}
}

// ---------- exports ----------

func engineStart() (rc C.int) {
	defer func() {
		if rec := recover(); rec != nil {
			recordDiagLine(fmt.Sprintf("recovered panic in start: %v", rec))
			logf("site: start failed")
			rc = 1
		}
	}()
	installDiagStderr()
	if err := startEngine(); err != nil {
		logf("site: start failed: %v", err)
		return 1
	}
	return 0
}

func engineStop() {
	defer func() {
		if rec := recover(); rec != nil {
			recordDiagLine(fmt.Sprintf("recovered panic in stop: %v", rec))
		}
	}()
	gMu.Lock()
	defer gMu.Unlock()
	if g == nil {
		return
	}
	g.setPhase(phaseStopping)
	close(g.quit)
	// Serialize with save/apply/heal: an in-flight apply or
	// heal rebuild must finish (or observe quit and bail)
	// before stop captures and closes the box/listeners, or
	// the rebuild resurrects them after stop returns and a
	// Stop->Start runs two cores. Quit is closed first so
	// queued applies bail at their post-lock re-check instead
	// of starting new work behind this wait.
	g.lifecycleMu.Lock()
	g.lifecycleMu.Unlock()
	// Reverse of startup (box -> origin -> front -> loops):
	// stop announcing, stop accepting, drain origin, close
	// the core, then reap child processes (browser).
	g.mu.Lock()
	frontLn, frontSrv, frontCL := g.frontLn, g.frontSrv, g.frontCL
	httpSrv, box, tgTimer := g.httpSrv, g.box, g.tgTimer
	g.mu.Unlock()
	if tgTimer != nil {
		tgTimer.Stop()
	}
	if frontLn != nil {
		_ = frontLn.Close()
	}
	if frontSrv != nil {
		_ = frontSrv.Close()
	}
	if frontCL != nil {
		_ = frontCL.Close()
	}
	if httpSrv != nil {
		_ = httpSrv.Close()
	}
	if box != nil {
		_ = box.Close()
	}
	shutdownBrowser()
	// Wait (bounded) for watchdog/tunnel supervisor to
	// quiesce so a Stop->Start cannot run two tunnel
	// supervisors over the shared upstream globals.
	done := make(chan struct{})
	go func() { g.wg.Wait(); close(done) }()
	select {
	case <-done:
	case <-time.After(15 * time.Second):
		logf("site: background tasks did not stop in time")
		// Refuse the next start until the old loops truly
		// quiesce: two supervisors over shared upstream
		// globals is worse than a refused start.
		stopPending = done
	}
	g.setPhase(phaseStopped)
	g = nil
}

func engineStatus() *C.char { return C.CString(statusJSON()) }

func statusJSON() (out string) {
	defer func() {
		if rec := recover(); rec != nil {
			recordDiagLine(fmt.Sprintf("recovered panic in status: %v", rec))
			out = `{"running":false}`
		}
	}()
	gMu.Lock()
	e := g
	gMu.Unlock()
	return statusJSONFor(e)
}

func statusJSONFor(e *engine) string {
	if e == nil {
		// build_version is reported before start too, so the
		// launcher can refuse a below-floor package and roll
		// back to its backup before anything runs.
		raw, _ := json.Marshal(map[string]any{
			"running": false, "build_version": buildVersion,
		})
		return string(raw)
	}
	e.mu.Lock()
	hostKnown, terr, up := e.tunnelHost != "", e.tunnelErr, e.tunnelUp && e.tunnelVerified && e.coreHealthy
	health, heals, trestarts, last := e.health, e.healCount, e.tunnelRestarts, e.lastCheck
	e.mu.Unlock()
	// Count what nodes() would actually publish right now, so
	// this can never drift from the subscription contents.
	nodeCount := 0
	if !e.guardSleep {
		nodeCount = len(e.nodes())
	}
	// Desensitized by design: no node links, no subscription content
	// or path, no tunnel hostname, no UUID/keys. The owner reads
	// those from the 0600 nodes file; Status() is safe to log.
	raw, _ := json.Marshal(map[string]any{
		"running": true, "port": e.port,
		"remote_up": up, "remote_host_known": hostKnown,
		"remote_error":    e.redactTunnel(terr),
		"remote_restarts": trestarts, "heal_count": heals,
		"health": health, "uptime_s": e.uptimeSec(),
		"build_version": buildVersion,
		"last_check":    last.Format(time.RFC3339),
		"count":         nodeCount, "owner_file": e.notesFileName(),
		"logs": logTail(30),
	})
	return string(raw)
}

// bareBinary marks the plain-binary local form (main), as
// opposed to the launcher loading the .so on a real deployment.
// TG notices never fire from the bare form unless explicitly
// allowed, so a local trial run cannot message the owner.
var bareBinary bool

// processExit is a seam for tests; production exits the host.
var processExit = os.Exit

func main() {
	bareBinary = true
	if err := startEngine(); err != nil {
		fmt.Println(currentLogPrefix()+":", redact(err.Error()))
		os.Exit(1)
	}
	select {}
}
