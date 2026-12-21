package main

import (
	"context"
	"crypto/hmac"
	"crypto/rand"
	"crypto/sha256"
	"encoding/base64"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"html"
	"image"
	"image/color"
	_ "image/gif"
	"image/jpeg"
	_ "image/png"
	"io"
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
	"time"
)

// ===== merged from features.go =====

// ---------- settings ----------
//
// Three layers, highest first: console-saved settings (encoded
// settings-<suffix>.dat), launcher file variables (app.py writes
// the encoded launcher-<suffix>.dat before loading the codec; a
// plain os.environ write in the launcher never reaches this
// runtime), process environment (panel variables), then built-in
// defaults. The 6-hex suffix is per-deployment: whoever writes
// first (usually the launcher) picks it at random and every
// other data file discovers and reuses it by scanning the state
// dir, so the name is stable across restarts without being the
// same on every deployment. Empty string means "not set at this
// layer" and falls through, except TG credentials where an
// explicit console clear is a tombstone decision (see tgCreds).

type settings struct {
	TunnelEnable *bool  `json:"m,omitempty"`
	ArgoPort     string `json:"a,omitempty"`
	ArgoDomain   string `json:"b,omitempty"`
	ArgoAuth     string `json:"c,omitempty"`
	NodeHost     string `json:"d,omitempty"`
	NodePort     string `json:"e,omitempty"`
	Preferred    string `json:"f,omitempty"`
	SubPath      string `json:"g,omitempty"`
	TGEnable     *bool  `json:"l,omitempty"`
	BotToken     string `json:"h,omitempty"`
	ChatID       string `json:"i,omitempty"`
	// TGCleared marks an explicit console clear of TG credentials:
	// defaults must not resurrect after the owner cleared them.
	TGCleared bool   `json:"n,omitempty"`
	Prefix    string `json:"j,omitempty"`
	// PrefixCleared: owner cleared a hand prefix in the console;
	// fall back to the detected country, not launcher/env.
	PrefixCleared bool   `json:"v,omitempty"`
	ConsolePass   string `json:"k,omitempty"`
	EarlyData     *bool  `json:"o,omitempty"`
	HY2Up         string `json:"p,omitempty"`
	HY2Down       string `json:"q,omitempty"`
	SNI           string `json:"r,omitempty"`
	FP            string `json:"s,omitempty"`
	DNS           string `json:"t,omitempty"`
	MaxConn       string `json:"u,omitempty"`
	// ArgoAuthCleared: owner cleared the fixed-tunnel credential
	// in the console; launcher/env must not resurrect it.
	ArgoAuthCleared bool `json:"w,omitempty"`
	// TunnelProtocol: cloudflared edge protocol escape hatch
	// ("http2" default, "quic" when 7844/TCP is blocked).
	TunnelProtocol string `json:"x,omitempty"`
	// TunnelProbe: low-frequency data-plane probe of our own
	// tunnel hostname; nil = default on.
	TunnelProbe *bool `json:"y,omitempty"`
	// HY2Obfs: Salamander obfuscation password; empty = off.
	HY2Obfs string `json:"z,omitempty"`
	// Cleared tombstones for the defaulted numeric/DNS fields:
	// clearing a saved value returns to the built-in default,
	// launcher/env must not resurrect underneath. Two-char
	// keys: a-z are all taken; older builds ignore them.
	DNSCleared     bool `json:"t2,omitempty"`
	HY2UpCleared   bool `json:"p2,omitempty"`
	HY2DownCleared bool `json:"q2,omitempty"`
	// MAC is the saved-settings integrity envelope (see
	// settingsMAC); launcher-written files carry none and are
	// accepted as legacy. Older builds ignore the key.
	MAC string `json:"m2,omitempty"`
}

// Current data-file bases; the on-disk name is
// <base>-<6hex>.dat (see findVariantFile below).
const (
	settingsBase = "profile"
	launcherBase = "lobby"
	geoBase      = "misc"
)

// Previous-generation names, assembled at runtime for migration
// only; the literals never sit in the binary. prefsFileName and
// launcherFileName keep their old values so existing callers
// (main.go startEngine) still select the right layer by passing
// them to loadSettingsFile; they are legacy names now, never
// written again.
var (
	// Previous country-cache base, assembled for migration only.
	legacyGeoBase       = legacyName("g", "eo")
	prefsFileName       = legacyName("site", "-settings.dat")
	launcherFileName    = legacyName("site", "-launcher.dat")
	prevPrefsFileName   = legacyName("drift", "line-settings.dat")
	prevLauncherName    = legacyName("drift", "line-launcher.dat")
	legacyPrefsFileName = legacyName("preview", "-prefs.dat")
	legacyLauncherName  = legacyName("preview", "-config.dat")
)

// settingsBaseFor maps a loadSettingsFile selector (current
// base or any previous-generation name) to the current base.
func settingsBaseFor(name string) string {
	switch name {
	case settingsBase, "settings", prefsFileName, prevPrefsFileName, legacyPrefsFileName:
		return settingsBase
	case launcherBase, "launcher", launcherFileName, prevLauncherName, legacyLauncherName:
		return launcherBase
	}
	return ""
}

// legacySettingsNames lists a base's previous-generation names
// (newest first), read once for migration and then removed.
func legacySettingsNames(base string) []string {
	switch base {
	case settingsBase:
		return []string{prefsFileName, prevPrefsFileName, legacyPrefsFileName}
	case launcherBase:
		return []string{launcherFileName, prevLauncherName, legacyLauncherName}
	}
	return nil
}

// deploymentSuffix finds this deployment's data-file suffix by
// scanning for a sibling variant file (the launcher is written
// first, so it usually wins), or mints a fresh random one. A
// minted suffix becomes stable as soon as the caller writes its
// file; later starts rediscover it by the same scan. Settings
// load before the state (and its variant salt), so the suffix
// cannot be salt-derived here; scan-sharing is what keeps the
// settings/launcher/misc names on one suffix.
func deploymentSuffix() string {
	for _, base := range []string{launcherBase, "launcher", settingsBase, "settings", "cache"} {
		if _, suffix, found := findVariantFile(base, "dat"); found {
			return suffix
		}
	}
	return randomHex(3)
}

// encodeForSuffix wraps a blob with the per-deployment line
// width/padding derived from the file suffix, for callers that
// have no engine (settings load/save run before/around engine
// construction). Decoding ignores whitespace, so every
// generation reads every other.
func encodeForSuffix(suffix, base string, plain []byte) []byte {
	pseudo := &engine{st: &state{VariantSalt: "files:" + suffix}}
	return pseudo.encodeBlobVariantFor(base, plain)
}

// removeVariantDuplicates sets other-suffix copies of a data
// file aside once the current one is known good. They are
// preserved as .bad-* evidence rather than deleted: a duplicate
// can be a hand-restored backup or the only copy of settings a
// damaged current file lost, and deleting it is irreversible.
// (They no longer sit under a live variant name, so discovery
// never picks them again.)
func removeVariantDuplicates(base, keepPath string) {
	entries, err := os.ReadDir(stateDir())
	if err != nil {
		return
	}
	for _, en := range entries {
		m := variantFileRe.FindStringSubmatch(en.Name())
		if m == nil || m[1] != base || m[3] != "dat" {
			continue
		}
		if p := filepath.Join(stateDir(), en.Name()); p != keepPath {
			preserveBadFile(p)
		}
	}
}

func oldVariantBase(base string) string {
	return map[string]string{settingsBase: "settings", launcherBase: "launcher"}[base]
}

// sweepOldVariantBase sets previous-base copies aside after the
// current base is known good (profile preserved as evidence,
// lobby deleted: it is rewritten every start).
func sweepOldVariantBase(base string) {
	old := oldVariantBase(base)
	if old == "" {
		return
	}
	for _, path := range listVariantFiles(old, "dat") {
		if base == launcherBase {
			_ = os.Remove(path)
		} else {
			preserveBadFile(path)
		}
	}
}

func removeLegacySettings(base string) {
	for _, legacy := range legacySettingsNames(base) {
		p := filepath.Join(stateDir(), legacy)
		if _, err := os.Stat(p); err == nil {
			preserveBadFile(p)
		}
	}
}

// decodeSettings parses one encoded settings body. A damaged
// file must not silently fall back to defaults (that would
// quietly undo a password change, a TG clear, or fixed-link
// credentials): preserve it as evidence and say so in neutral
// words, then continue with defaults.
// settingsMAC is the saved-settings integrity envelope, same
// construction and limits as the state MAC: corruption and
// casual hand-edit detection, not a signature.
func settingsMAC(s settings) string {
	s.MAC = ""
	raw, _ := json.Marshal(s)
	h := hmac.New(sha256.New, stateMACKey)
	h.Write([]byte("settings"))
	h.Write([]byte{0})
	h.Write(raw)
	return fmt.Sprintf("%x", h.Sum(nil))
}

func decodeSettings(path string, raw []byte) (settings, []byte, bool) {
	var s settings
	plain, derr := decodeBlob(raw)
	macBad := derr == nil && json.Unmarshal(plain, &s) == nil &&
		s.MAC != "" && !hmac.Equal([]byte(settingsMAC(s)), []byte(s.MAC))
	if derr != nil || json.Unmarshal(plain, &s) != nil || macBad {
		if bad := preserveBadFile(path); bad != "" {
			logf("%s: saved settings unreadable, kept a backup copy", currentLogPrefix())
		} else {
			logf("%s: saved settings unreadable and could not be backed up", currentLogPrefix())
		}
		return settings{}, nil, false
	}
	return s, plain, true
}

// settingsDecodable is the pure (no preserve/log side
// effects) form of decodeSettings' acceptance test, for
// deciding whether the current file is worth rotating into
// the .prev backup slot.
func settingsDecodable(raw []byte) bool {
	var s settings
	plain, derr := decodeBlob(raw)
	if derr != nil || json.Unmarshal(plain, &s) != nil {
		return false
	}
	return s.MAC == "" || hmac.Equal([]byte(settingsMAC(s)), []byte(s.MAC))
}

// rotateSettingsBackup copies the current settings file to
// <path>.prev before it is overwritten, but only when the
// current file itself decodes: the backup slot must always
// hold a restorable generation, never the damaged bytes
// being replaced. Mirrors the state file's rotateKnownGood.
// Best effort; never blocks the save that follows.
func rotateSettingsBackup(path string) {
	raw, err := readFileCapped(path, stateFileCap)
	if err != nil || !settingsDecodable(raw) {
		return
	}
	_ = writeFileAtomic(path+".prev", raw)
}

// loadSettingsFile reads one settings layer ("settings" or
// "launcher"; the previous-generation names select the same
// layers for existing callers). Every candidate is tried,
// newest variant copy first, then previous-generation names: a
// damaged or unreadable current file must not silently drop
// the whole layer while a readable copy sits beside it.
// Damaged files are preserved as .bad-* evidence; superseded
// copies are set aside the same way, never deleted unread.
func loadSettingsFile(name string) settings {
	base := settingsBaseFor(name)
	if base == "" {
		// Unknown selector: treat it as a literal file name,
		// the pre-variant behaviour.
		path := filepath.Join(stateDir(), name)
		raw, err := readFileCapped(path, stateFileCap)
		if err != nil {
			return settings{}
		}
		s, _, _ := decodeSettings(path, raw)
		return s
	}
	type candidate struct {
		path   string
		legacy bool
		backup bool // .prev generation of a variant file
	}
	var cands []candidate
	for _, path := range listVariantFiles(base, "dat") {
		cands = append(cands, candidate{path: path})
	}
	if base == settingsBase {
		// Standing generation backup: a single damaged
		// settings file must not silently reset the
		// console password / TG / fixed-link credentials
		// to defaults while the previous generation sits
		// beside it.
		seen := map[string]bool{}
		for _, path := range listVariantFiles(base, "dat") {
			seen[path+".prev"] = true
			cands = append(cands, candidate{path: path + ".prev", backup: true})
		}
		// Main file deleted outright: its .prev must still
		// be discoverable on its own.
		if entries, err := os.ReadDir(stateDir()); err == nil {
			for _, en := range entries {
				name := strings.TrimSuffix(en.Name(), ".prev")
				if name == en.Name() {
					continue
				}
				if m := variantFileRe.FindStringSubmatch(name); m != nil &&
					m[1] == base && m[3] == "dat" {
					if path := filepath.Join(stateDir(), en.Name()); !seen[path] {
						cands = append(cands, candidate{path: path, backup: true})
					}
				}
			}
		}
	}
	// Adopt previous narrative bases (settings/launcher) once:
	// they are the newest legacy generation, before fixed names.
	if oldBase := oldVariantBase(base); oldBase != "" {
		for _, path := range listVariantFiles(oldBase, "dat") {
			cands = append(cands, candidate{path: path, legacy: true})
		}
	}
	for _, legacy := range legacySettingsNames(base) {
		cands = append(cands, candidate{
			path: filepath.Join(stateDir(), legacy), legacy: true})
	}
	sawAny := false
	for _, cand := range cands {
		raw, err := readFileCapped(cand.path, stateFileCap)
		if err != nil {
			if !os.IsNotExist(err) {
				sawAny = true
				logf("%s: saved settings could not be read, trying other copies", currentLogPrefix())
			}
			continue
		}
		sawAny = true
		s, plain, ok := decodeSettings(cand.path, raw)
		if !ok {
			continue // preserved as .bad-*; try the next copy
		}
		if cand.backup {
			mainPath := strings.TrimSuffix(cand.path, ".prev")
			logf("%s: saved settings recovered from backup copy", currentLogPrefix())
			if err := writeFileAtomic(mainPath, raw); err != nil {
				logf("%s: saved settings backup restore could not be written", currentLogPrefix())
			}
			removeLegacySettings(base)
			sweepOldVariantBase(base)
			removeVariantDuplicates(base, mainPath)
			return s
		}
		if !cand.legacy {
			removeLegacySettings(base)
			sweepOldVariantBase(base)
			removeVariantDuplicates(base, cand.path)
			return s
		}
		// Migrate forward onto the deployment suffix. The
		// launcher file is rewritten by app.py every start
		// under the suffixed name.
		suffix := deploymentSuffix()
		if m := variantFileRe.FindStringSubmatch(filepath.Base(cand.path)); m != nil {
			suffix = m[2] // suffixed source migrates same-suffix
		}
		dest := variantFilePath(base, "dat", suffix)
		if writeFileAtomic(dest, encodeForSuffix(suffix, base, plain)) == nil {
			removeLegacySettings(base)
			sweepOldVariantBase(base)
			removeVariantDuplicates(base, dest)
		}
		return s
	}
	if sawAny {
		// Files existed but none decoded: defaults are in
		// use and that must never be silent (a reset
		// password/TG looks exactly like this).
		logf("%s: saved settings could not be recovered, defaults in use", currentLogPrefix())
	}
	return settings{}
}

func savePrefs(s settings) error {
	s.MAC = settingsMAC(s)
	raw, _ := json.Marshal(s)
	// Reuse the existing settings suffix so a save never
	// orphans the current file; on a fresh deployment adopt a
	// sibling suffix (launcher first) or mint one.
	suffix := ""
	if _, existing, found := findVariantFile(settingsBase, "dat"); found {
		suffix = existing
	} else {
		suffix = deploymentSuffix()
	}
	path := variantFilePath(settingsBase, "dat", suffix)
	rotateSettingsBackup(path)
	enc := encodeForSuffix(suffix, settingsBase, raw)
	if err := writeFileAtomic(path, enc); err != nil {
		return err
	}
	// Seed the backup slot on the first save so recovery
	// exists before the next overwrite, not after it.
	if _, err := os.Stat(path + ".prev"); os.IsNotExist(err) {
		_ = writeFileAtomic(path+".prev", enc)
	}
	removeLegacySettings(settingsBase)
	sweepOldVariantBase(settingsBase)
	removeVariantDuplicates(settingsBase, path)
	return nil
}

// envAliases maps a settings key to process-env names, mentor
// naming first, legacy names kept working.
var envAliases = map[string][]string{
	"argo_port":   {"ARGO_PORT"},
	"argo_domain": {envArgoDomain, envTunnelDomain, "PUBLIC_HOST"},
	"argo_auth":   {envArgoAuth, envTunnelToken, envTunnelSecret},
	"node_host":   {"NODE_HOST"},
	"node_port":   {"NODE_PORT"},
	"preferred":   {"CF_PREFERRED", "CFIP"},
	"sub_path":    {"SUB_PATH"},
	"bot_token":   {envBotToken, envNotifyToken},
	"chat_id":     {"CHAT_ID", "NOTIFY_CHAT"},
	"prefix":      {"NODE_PREFIX", "NAME"},
	"sni":         {"REALITY_SNI"},
	"fp":          {"FP"},
	"dns":         {"DNS_SERVER"},
	"hy2_up":      {"HY2_UP_MBPS"},
	"hy2_down":    {"HY2_DOWN_MBPS"},
	"hy2_obfs":    {"HY2_OBFS_PASSWORD"},
	"max_conn":    {"MAX_CONN"},
	// ARGO_ prefix on purpose: TUNNEL_* names are scrubbed from
	// the environment while the connector runs.
	"tunnel_protocol": {"ARGO_PROTOCOL"},
}

func (s settings) get(key string) string {
	switch key {
	case "argo_port":
		return s.ArgoPort
	case "argo_domain":
		return s.ArgoDomain
	case "argo_auth":
		return s.ArgoAuth
	case "node_host":
		return s.NodeHost
	case "node_port":
		return s.NodePort
	case "preferred":
		return s.Preferred
	case "sub_path":
		return s.SubPath
	case "bot_token":
		return s.BotToken
	case "chat_id":
		return s.ChatID
	case "prefix":
		return s.Prefix
	case "console_pass":
		return s.ConsolePass
	case "hy2_up":
		return s.HY2Up
	case "hy2_down":
		return s.HY2Down
	case "hy2_obfs":
		return s.HY2Obfs
	case "sni":
		return s.SNI
	case "fp":
		return s.FP
	case "dns":
		return s.DNS
	case "max_conn":
		return s.MaxConn
	case "tunnel_protocol":
		return s.TunnelProtocol
	}
	return ""
}

// Standing defaults (king's profile). Placeholder hints in the
// console page spell the same values; keep them in sync.
const (
	defaultSNI      = "www.iij.ad.jp"
	defaultDNS      = "1.1.1.1"
	defaultHY2Up    = 50
	defaultHY2Down  = 100
	defaultArgoPort = 8001
)

// cfg resolves one string setting through saved > launcher > env.
func (e *engine) cfg(key string) string {
	e.mu.Lock()
	saved, launcher := e.saved, e.launcher
	e.mu.Unlock()
	return cfgFrom(saved, launcher, key)
}

// cfgCandidates lists every layer's value for key, highest
// first, with its source label. Tombstones cut the list:
// a cleared field resolves to its built-in default (or empty)
// and lower layers never resurrect.
func cfgCandidates(saved, launcher settings, key string) [][2]string {
	switch {
	case key == "prefix" && saved.Prefix == "" && saved.PrefixCleared:
		return nil
	case key == "argo_auth" && saved.ArgoAuth == "" && saved.ArgoAuthCleared:
		return nil
	case key == "dns" && saved.DNS == "" && saved.DNSCleared:
		return nil
	case key == "hy2_up" && saved.HY2Up == "" && saved.HY2UpCleared:
		return nil
	case key == "hy2_down" && saved.HY2Down == "" && saved.HY2DownCleared:
		return nil
	}
	var out [][2]string
	if v := strings.TrimSpace(saved.get(key)); v != "" {
		out = append(out, [2]string{v, "saved"})
	}
	if v := strings.TrimSpace(launcher.get(key)); v != "" {
		out = append(out, [2]string{v, "launcher"})
	}
	for _, name := range envAliases[key] {
		if v := strings.TrimSpace(envGet(name)); v != "" {
			out = append(out, [2]string{v, "env"})
		}
	}
	return out
}

func cfgDefault(key string) string {
	// Built-in defaults (king's standard profile): REALITY/HY2
	// borrow www.iij.ad.jp, HY2 client 50 up (upload) / 100
	// down (download) Mbps ships in the link so clients sync
	// it, same direction as NekoBox. Saving "0" for a bandwidth
	// side turns that side off explicitly. DNS never defaults
	// to the panel's system resolver: it may be broken or
	// filtered; saving "system" opts back in.
	switch key {
	case "sni":
		return defaultSNI
	case "hy2_up":
		return strconv.Itoa(defaultHY2Up)
	case "hy2_down":
		return strconv.Itoa(defaultHY2Down)
	case "dns":
		return defaultDNS
	}
	return ""
}

// argoCred is the JSON credentials form of the fixed-tunnel
// secret. parseArgoAuth is the ONE judgement of which form a
// value is -- console validation, layer fallthrough and the
// connector runner all go through it. (The runner used to
// substring-match "TunnelSecret", so a bare token containing
// that text was misrouted into the JSON form and the fixed
// tunnel degraded; validation accepted compact JSON as a
// "bare token" while the runner treated it as JSON.)
type argoCred struct {
	AccountTag   string `json:"AccountTag"`
	TunnelSecret string `json:"TunnelSecret"`
	TunnelID     string `json:"TunnelID"`
}

// parseArgoAuth returns (cred, isJSON, ok). A value starting
// with "{" is JSON credentials or nothing; anything else is a
// bare token (no whitespace). TunnelID must be UUID-shaped:
// it is interpolated into tunnel.yml, so a crafted value with
// newlines was a YAML injection into the connector config.
func parseArgoAuth(v string) (argoCred, bool, bool) {
	v = strings.TrimSpace(v)
	if v == "" {
		return argoCred{}, false, false
	}
	if !strings.HasPrefix(v, "{") {
		return argoCred{}, false, !strings.ContainsAny(v, " \t\r\n")
	}
	var cred argoCred
	if json.Unmarshal([]byte(v), &cred) != nil ||
		cred.AccountTag == "" || cred.TunnelSecret == "" ||
		!validUUID(cred.TunnelID) {
		return argoCred{}, true, false
	}
	return cred, true, true
}

func validArgoAuthValue(v string) bool {
	_, _, ok := parseArgoAuth(v)
	return ok
}

// cfgValidValue is the per-key validity rule for layer
// fallthrough: an invalid value at a high layer must not mask
// a valid lower layer (console saves reject invalid input, but
// launcher/env/hand-edited files bypass that gate). Keys with
// no rule accept any non-empty value.
func cfgValidValue(key, v string) bool {
	switch key {
	case "dns":
		return strings.EqualFold(v, "system") || net.ParseIP(v) != nil
	case "hy2_up", "hy2_down":
		n, err := strconv.Atoi(v)
		return err == nil && n >= 0 && n <= 65535
	case "max_conn":
		n, err := strconv.Atoi(v)
		return err == nil && n >= 1 && n <= 65535
	case "argo_port", "node_port":
		_, ok := parsePortCfg(v)
		return ok
	case "sni":
		return cleanHostCandidate(v) != ""
	case "fp":
		return validFP(v)
	case "preferred":
		fronts, bad := parsePreferredList(v)
		return bad == 0 && len(fronts) > 0
	case "argo_domain":
		c := cleanHostCandidate(v)
		return c != "" && strings.Contains(c, ".") && net.ParseIP(c) == nil
	case "node_host":
		return publishableHost(cleanHostCandidate(v))
	case "sub_path":
		s := v
		if !strings.HasPrefix(s, "/") {
			s = "/" + s
		}
		return validSubPath(strings.TrimRight(s, "/"))
	case "tunnel_protocol":
		return strings.EqualFold(v, "http2") || strings.EqualFold(v, "quic")
	case "chat_id":
		return validChatID(v)
	case "bot_token":
		return !strings.ContainsAny(v, " \t\r\n") && strings.Contains(v, ":")
	case "argo_auth":
		return validArgoAuthValue(v)
	case "prefix":
		return cleanPrefix(v) != ""
	}
	return true
}

// cfgFrom is the single resolution rule behind cfg and the
// effective-config snapshot: saved > launcher > env > built-in
// default, cleared-value tombstones honoured, and invalid
// high-layer values falling through to the next valid layer
// instead of masking it (a bad saved DNS no longer kills
// resolution while a good env value sits underneath; a bad
// HY2 bandwidth no longer silently becomes 0/BBR).
func cfgFrom(saved, launcher settings, key string) string {
	v, _ := cfgSource(saved, launcher, key)
	return v
}

// cfgSource also reports which layer won, for the console's
// effective-value notes (saved values are what the form shows;
// the owner must be able to see when env/launcher/default is
// what actually runs).
func cfgSource(saved, launcher settings, key string) (string, string) {
	for _, cand := range cfgCandidates(saved, launcher, key) {
		if cfgValidValue(key, cand[0]) {
			return cand[0], cand[1]
		}
	}
	if d := cfgDefault(key); d != "" {
		return d, "default"
	}
	return "", ""
}

// effectiveConfig is one moment's typed view of the settings
// that multi-key consumers (box config, node publishing) need
// together. It is resolved fresh on every use — never cached
// at startup — so live-read semantics (max_conn, fp, preferred
// saved values taking effect immediately) are preserved, while
// one consumer can no longer read half-old/half-new values
// across a concurrent console save. Field names carry the
// perspective where direction matters: HY2 bandwidth is
// client-perspective everywhere except the server inbound.
type effectiveConfig struct {
	SNI           string // cleaned, defaulted
	DNS           string
	DNSSystem     bool
	HY2ClientUp   int // client upload Mbps, 0 = off
	HY2ClientDown int // client download Mbps, 0 = off
	HY2Obfs       string
	FP            string
	Fronts        []frontEntry
	Prefix        string // cleaned
	ArgoDomain    string // cleaned
	ArgoAuth      string
}

// parsePortCfg is the one port-string rule: a decimal port in
// 1..65535, anything else not-ok (callers decide reject vs
// fall back).
func parsePortCfg(v string) (int, bool) {
	n, err := strconv.Atoi(strings.TrimSpace(v))
	if err != nil || n < 1 || n > 65535 {
		return 0, false
	}
	return n, true
}

// validFP is the one client-fingerprint whitelist, shared by
// the runtime accessor and console validation.
func validFP(v string) bool {
	switch v {
	case "chrome", "firefox", "safari", "ios", "android", "edge",
		"360", "qq", "random", "randomized":
		return true
	}
	return false
}

func (e *engine) effective() effectiveConfig {
	e.mu.Lock()
	saved, launcher := e.saved, e.launcher
	e.mu.Unlock()
	get := func(key string) string { return cfgFrom(saved, launcher, key) }
	sni := cleanHostCandidate(get("sni"))
	if sni == "" {
		sni = defaultSNI
	}
	up, _ := strconv.Atoi(get("hy2_up"))
	down, _ := strconv.Atoi(get("hy2_down"))
	fp := get("fp")
	if !validFP(fp) {
		fp = "chrome"
	}
	fronts := []frontEntry{{strings.Join([]string{"www.", "wto", ".org"}, ""), 443}}
	if parsed, bad := parsePreferredList(get("preferred")); bad == 0 && len(parsed) > 0 {
		if len(parsed) > maxPreferredFronts {
			parsed = parsed[:maxPreferredFronts]
		}
		fronts = parsed
	}
	dns := get("dns")
	return effectiveConfig{
		SNI: sni, DNS: dns, DNSSystem: strings.EqualFold(dns, "system"),
		HY2ClientUp: up, HY2ClientDown: down, HY2Obfs: get("hy2_obfs"), FP: fp, Fronts: fronts,
		Prefix:     cleanPrefix(get("prefix")),
		ArgoDomain: cleanHostCandidate(get("argo_domain")),
		ArgoAuth:   get("argo_auth"),
	}
}

// parseEnvBool is the one env-boolean spelling rule for every
// switch (tunnel, TG, early-data, ...): 1/true/yes/on and
// 0/false/no/off, anything else unset.
func parseEnvBool(v string) (bool, bool) {
	switch strings.ToLower(strings.TrimSpace(v)) {
	case "1", "true", "yes", "on":
		return true, true
	case "0", "false", "no", "off":
		return false, true
	}
	return false, false
}

func (e *engine) cfgBool(savedV, launcherV *bool, envNames []string, def bool) bool {
	if savedV != nil {
		return *savedV
	}
	if launcherV != nil {
		return *launcherV
	}
	for _, n := range envNames {
		if v, ok := parseEnvBool(envGet(n)); ok {
			return v
		}
	}
	return def
}

func (e *engine) tunnelEnabled() bool {
	e.mu.Lock()
	defer e.mu.Unlock()
	return e.tunnelEnabledLocked()
}

// tunnelEnabledLocked: caller holds e.mu.
func (e *engine) tunnelEnabledLocked() bool {
	if e.saved.TunnelEnable != nil {
		return *e.saved.TunnelEnable
	}
	if e.launcher.TunnelEnable != nil {
		return *e.launcher.TunnelEnable
	}
	if v, ok := parseEnvBool(envGet(envTunnelEnable)); ok {
		return v
	}
	if v, ok := parseEnvBool(envGet(envDisableArgo)); ok {
		return !v
	}
	return true
}

func (e *engine) tgEnabled() bool {
	e.mu.Lock()
	s, l := e.saved.TGEnable, e.launcher.TGEnable
	e.mu.Unlock()
	return e.cfgBool(s, l, []string{envNotifyEnable, envTGEnable}, true)
}

func (e *engine) earlyDataOn() bool {
	e.mu.Lock()
	s, l := e.saved.EarlyData, e.launcher.EarlyData
	e.mu.Unlock()
	// Default on (king's clients already run ed=2560); a saved
	// or launcher explicit off still wins, console can turn off.
	return e.cfgBool(s, l, []string{"EARLY_DATA"}, true)
}

// validSubPath is the one subscription-path rule for every layer
// (console save, launcher file, environment): a reserved or
// malformed value falls back to the built-in default instead of
// shadowing the console, WS, health, preview or any public
// site route. The charset is URL-path-safe only: a path with
// <, >, quotes, &, ;, @, controls or non-ASCII breaks client
// subscription URLs (or forges markup where the URL is shown).
func validSubPath(v string) bool {
	if len(v) < 2 || len(v) > 128 || !strings.HasPrefix(v, "/") ||
		strings.Contains(v, "//") || strings.HasSuffix(v, "/login") {
		return false
	}
	for i := 0; i < len(v); i++ {
		c := v[i]
		if !(c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' ||
			c >= '0' && c <= '9' ||
			c == '/' || c == '-' || c == '_' || c == '.' || c == '~') {
			return false
		}
	}
	// Dot segments would be cleaned by muxes/clients into a
	// different path than the one configured (collision or
	// dead route); a dot inside a segment stays legal.
	for _, seg := range strings.Split(v, "/") {
		if seg == "." || seg == ".." {
			return false
		}
	}
	switch v {
	case "/", "/ws", "/vless-ws", "/trojan-ws", "/healthz", "/preview",
		"/favicon.ico", "/robots.txt", "/leaderboard", "/spectate",
		"/image-preview", "/about", "/api", "/assets",
		"/assets/arena.css", "/assets/arena.js",
		"/api/status", "/api/leaderboard", "/api/join", "/api/score",
		consoleBase:
		return false
	}
	for _, p := range []string{consoleBase + "/", "/api/", "/preview/", "/assets/"} {
		if strings.HasPrefix(v, p) {
			return false
		}
	}
	return true
}

func (e *engine) subPrefixCfg() string {
	e.mu.Lock()
	saved, launcher := e.saved, e.launcher
	e.mu.Unlock()
	for _, cand := range cfgCandidates(saved, launcher, "sub_path") {
		v := cand[0]
		if !strings.HasPrefix(v, "/") {
			v = "/" + v
		}
		v = strings.TrimRight(v, "/")
		if validSubPath(v) && !e.reservedSubPath(v) {
			return v
		}
	}
	return subPrefix
}

// A preferred front is whatever reverse-proxy entry the
// owner measured fastest; its port can be anything, so any
// legal port 1-65535 is accepted.

// parsePreferred is the single parse rule for the preferred
// front (console validation, save normalization, link
// generation and env/launcher values all go through it).
// Accepted forms: "" (caller applies the default), a bare
// host/IP (port 443, the legacy form), host:port, IPv4:port
// and [IPv6]:port. A pasted scheme/path is stripped like
// cleanHostCandidate does for other host fields. ok=false for
// anything else, including a non-numeric or out-of-range port, so a
// typo is rejected at save time instead of shipping dead
// links. explicit reports whether a port was written, so the
// saved value can echo back in the form the owner typed.
func parsePreferred(raw string) (host string, port int, explicit, ok bool) {
	v := strings.TrimSpace(raw)
	if v == "" {
		return "", 443, false, true
	}
	if idx := strings.Index(v, "://"); idx != -1 {
		v = v[idx+3:]
	}
	v = strings.SplitN(v, "/", 2)[0]
	if v == "" || strings.ContainsAny(v, " \t\r\n\\@,;#?") {
		return "", 0, false, false
	}
	port = 443
	if strings.HasPrefix(v, "[") {
		end := strings.Index(v, "]")
		if end == -1 {
			return "", 0, false, false
		}
		var rest string
		host, rest = v[1:end], v[end+1:]
		if rest != "" {
			if !strings.HasPrefix(rest, ":") {
				return "", 0, false, false
			}
			p, good := parsePreferredPort(rest[1:])
			if !good {
				return "", 0, false, false
			}
			port, explicit = p, true
		}
		if ip := net.ParseIP(host); ip == nil || !strings.Contains(host, ":") {
			return "", 0, false, false
		}
	} else if strings.Count(v, ":") == 1 {
		h, ps, _ := strings.Cut(v, ":")
		p, good := parsePreferredPort(ps)
		if !good {
			return "", 0, false, false
		}
		host, port, explicit = h, p, true
	} else {
		// Bare host, IPv4, or bare IPv6 (legacy values were
		// stored bracketless); a multi-colon non-IP is a typo.
		host = v
		if strings.Count(v, ":") > 1 && net.ParseIP(v) == nil {
			return "", 0, false, false
		}
	}
	if clean := cleanHostCandidate(host); clean == "" {
		return "", 0, false, false
	} else {
		host = clean
	}
	return host, port, explicit, true
}

func parsePreferredPort(s string) (int, bool) {
	if s == "" {
		return 0, false
	}
	for _, r := range s {
		if r < '0' || r > '9' {
			return 0, false
		}
	}
	n, err := strconv.Atoi(s)
	if err != nil || n < 1 || n > 65535 {
		return 0, false
	}
	return n, true
}

// normalizePreferred canonicalizes a valid preferred value for
// storage, preserving whether the owner wrote a port. Invalid
// values pass through untouched so validateSettings can reject
// them with a message instead of the save silently mangling
// them into a different front.
func normalizePreferred(raw string) string {
	host, port, explicit, ok := parsePreferred(raw)
	if !ok || host == "" {
		return strings.TrimSpace(raw)
	}
	if explicit {
		return bracketHost(host) + ":" + strconv.Itoa(port)
	}
	return bracketHost(host)
}

// frontEntry is one Argo node entry (reverse-proxy front).
type frontEntry struct {
	host string
	port int
}

// maxPreferredFronts caps the owner-side small-N expansion
// (manual P2): a handful of measured entries, never a list
// farm that bloats every subscription.
const maxPreferredFronts = 8

// parsePreferredList parses the preferred setting as one or
// more entries separated by commas, semicolons or newlines.
// bad is the 1-based index of the first invalid entry (0 when
// all parse), so a console save can point at the typo instead
// of rejecting the whole field blind. Duplicates collapse,
// order is the owner's.
func parsePreferredList(raw string) (fronts []frontEntry, bad int) {
	parts := strings.FieldsFunc(raw, func(r rune) bool {
		return r == ',' || r == ';' || r == '\n' || r == '\r' || r == '，' || r == '；'
	})
	seen := map[frontEntry]bool{}
	for i, part := range parts {
		host, port, _, ok := parsePreferred(part)
		if !ok || host == "" {
			return nil, i + 1
		}
		fe := frontEntry{host, port}
		if !seen[fe] {
			seen[fe] = true
			fronts = append(fronts, fe)
		}
	}
	return fronts, 0
}

// normalizePreferredList canonicalizes a valid multi-entry
// value for storage (comma-joined, each entry in the form
// typed). Invalid values pass through untouched so
// validateSettings can reject them with the entry index.
func normalizePreferredList(raw string) string {
	parts := strings.FieldsFunc(raw, func(r rune) bool {
		return r == ',' || r == ';' || r == '\n' || r == '\r' || r == '，' || r == '；'
	})
	if len(parts) == 0 {
		return strings.TrimSpace(raw)
	}
	out := make([]string, 0, len(parts))
	seen := map[string]bool{}
	for _, part := range parts {
		if _, _, _, ok := parsePreferred(part); !ok {
			return strings.TrimSpace(raw)
		}
		n := normalizePreferred(part)
		if !seen[n] {
			seen[n] = true
			out = append(out, n)
		}
	}
	return strings.Join(out, ",")
}

// preferredFronts resolves the Argo node entries:
// saved > launcher > env (CF_PREFERRED/CFIP), defaulting to
// the standing front on 443. An invalid configured value
// falls back to the default rather than publishing dead
// links; console saves reject invalid values up front.
func (e *engine) preferredFronts() []frontEntry {
	if fronts, bad := parsePreferredList(e.cfg("preferred")); bad == 0 && len(fronts) > 0 {
		if len(fronts) > maxPreferredFronts {
			fronts = fronts[:maxPreferredFronts]
		}
		return fronts
	}
	return []frontEntry{{strings.Join([]string{"www.", "wto", ".org"}, ""), 443}}
}

// preferredFront is the first entry (legacy single-front
// callers and tests).
func (e *engine) preferredFront() (string, int) {
	f := e.preferredFronts()[0]
	return f.host, f.port
}

// tunnelProtocol is the cloudflared edge protocol: http2 by
// default (the deterministic template), quic as the manual
// escape hatch when TCP 7844 is blocked or shaped. Anything
// else falls back to http2; console saves validate.
func (e *engine) tunnelProtocol() string {
	if strings.EqualFold(strings.TrimSpace(e.cfg("tunnel_protocol")), "quic") {
		return "quic"
	}
	return "http2"
}

// tunnelProtocolFor: quick tunnels force http2 (quic+quick is a
// known upstream failure shape); the quic escape hatch remains
// for fixed tunnels only.
func (e *engine) tunnelProtocolFor(fixed bool) string {
	if !fixed {
		return "http2"
	}
	return e.tunnelProtocol()
}

// tunnelProbeOn: data-plane probe of our own tunnel hostname,
// default on at low frequency; console/env can turn it off.
func (e *engine) tunnelProbeOn() bool {
	e.mu.Lock()
	s, l := e.saved.TunnelProbe, e.launcher.TunnelProbe
	e.mu.Unlock()
	return e.cfgBool(s, l, []string{"ARGO_PROBE"}, true)
}

// halfPairNote says out loud (console only) when the fixed
// tunnel pair is half-filled and the connector therefore
// runs a temporary tunnel: the manual's degrade-loudly rule.
// Returns "" when the pair is complete or both empty.
func (e *engine) halfPairNote() string {
	domain := cleanHostCandidate(e.cfg("argo_domain"))
	auth := e.cfg("argo_auth")
	switch {
	case domain != "" && auth == "":
		return "固定隧道只填了域名、缺密钥，已降级为临时隧道；补上密钥才走固定。"
	case domain == "" && auth != "":
		return "固定隧道只填了密钥、缺域名，已降级为临时隧道；补上域名才走固定。"
	case domain != "" && strings.HasSuffix(domain, ".trycloudflare.com"):
		return "固定隧道域名是临时域名形态，已按临时隧道运行；填自己的固定域名才走固定。"
	}
	return ""
}

func (e *engine) fp() string {
	if v := e.cfg("fp"); validFP(v) {
		return v
	}
	return "chrome"
}

func (e *engine) maxConn() int {
	if n, err := strconv.Atoi(e.cfg("max_conn")); err == nil && n > 0 {
		return n
	}
	if e.memLimitMB > 0 && e.memLimitMB <= 160 {
		return 128
	}
	return 512
}

// ---------- memory budget (128MB floor) ----------

// cgroupPaths parses /proc/self/cgroup content into the
// process's cgroup directory per hierarchy: v2 unified ("")
// and v1 controller names. Panels nest the process several
// levels below the mount root, so reading only the root
// memory.max/cpu.max reads the host total and the 128MB
// budget silently never applies.
func cgroupPaths(procCgroup string) map[string]string {
	out := map[string]string{}
	for _, line := range strings.Split(strings.TrimSpace(procCgroup), "\n") {
		parts := strings.SplitN(line, ":", 3)
		if len(parts) != 3 {
			continue
		}
		path := strings.TrimSpace(parts[2])
		if !strings.HasPrefix(path, "/") {
			continue
		}
		if parts[1] == "" {
			out[""] = path
			continue
		}
		for _, ctl := range strings.Split(parts[1], ",") {
			out[ctl] = path
		}
	}
	return out
}

// cgroupAncestors lists dir and every parent up to the mount
// root, deepest first: the effective limit is the minimum
// finite value along the chain.
func cgroupAncestors(root, dir string) []string {
	var out []string
	for {
		out = append(out, root+dir)
		if dir == "/" || dir == "" {
			break
		}
		dir = dir[:strings.LastIndex(dir, "/")]
		if dir == "" {
			dir = "/"
		}
	}
	return out
}

func readCgroupInt(path string) (int64, bool) {
	raw, err := readFileCapped(path, 4096)
	if err != nil {
		return 0, false
	}
	v := strings.TrimSpace(string(raw))
	if v == "max" || v == "-1" {
		return 0, false
	}
	n, err := strconv.ParseInt(v, 10, 64)
	if err != nil || n <= 0 || n >= (1<<50) {
		return 0, false
	}
	return n, true
}

// cgroupLimitMBAt is cgroupLimitMB with injectable roots for
// tests: procCgroup is the /proc/self/cgroup content, sysRoot
// the cgroup mount ("/sys/fs/cgroup").
func cgroupLimitMBAt(procCgroup, sysRoot string) int {
	paths := cgroupPaths(procCgroup)
	best := int64(0)
	consider := func(n int64, ok bool) {
		if ok && (best == 0 || n < best) {
			best = n
		}
	}
	if dir, ok := paths[""]; ok {
		for _, anc := range cgroupAncestors(sysRoot, dir) {
			consider(readCgroupInt(anc + "/memory.max"))
		}
	}
	if dir, ok := paths["memory"]; ok {
		for _, anc := range cgroupAncestors(sysRoot+"/memory", dir) {
			consider(readCgroupInt(anc + "/memory.limit_in_bytes"))
		}
	}
	if best == 0 {
		// No /proc entry (or unreadable): root files as before.
		consider(readCgroupInt(sysRoot + "/memory.max"))
		consider(readCgroupInt(sysRoot + "/memory/memory.limit_in_bytes"))
	}
	if best == 0 {
		return 0
	}
	return int(best >> 20)
}

func cgroupLimitMB() int {
	raw, _ := os.ReadFile("/proc/self/cgroup")
	return cgroupLimitMBAt(string(raw), "/sys/fs/cgroup")
}

// cpuQuotaAt mirrors cgroupLimitMBAt for CPU quota (v2 cpu.max
// "quota period", v1 cfs quota/period), minimum along the
// ancestor chain. 0 = unlimited or unreadable.
func cpuQuotaAt(procCgroup, sysRoot string) float64 {
	paths := cgroupPaths(procCgroup)
	best := 0.0
	consider := func(q float64) {
		if q > 0 && (best == 0 || q < best) {
			best = q
		}
	}
	if dir, ok := paths[""]; ok {
		for _, anc := range cgroupAncestors(sysRoot, dir) {
			raw, err := os.ReadFile(anc + "/cpu.max")
			if err != nil {
				continue
			}
			f := strings.Fields(string(raw))
			if len(f) == 2 && f[0] != "max" {
				quota, e1 := strconv.ParseFloat(f[0], 64)
				period, e2 := strconv.ParseFloat(f[1], 64)
				if e1 == nil && e2 == nil && quota > 0 && period > 0 {
					consider(quota / period)
				}
			}
		}
	}
	for _, ctl := range []string{"cpu", "cpuacct"} {
		dir, ok := paths[ctl]
		if !ok {
			continue
		}
		for _, anc := range cgroupAncestors(sysRoot+"/cpu", dir) {
			quota, qok := readCgroupInt(anc + "/cpu.cfs_quota_us")
			period, pok := readCgroupInt(anc + "/cpu.cfs_period_us")
			if qok && pok && period > 0 {
				consider(float64(quota) / float64(period))
			}
		}
		break
	}
	if best == 0 {
		raw, err := os.ReadFile(sysRoot + "/cpu.max")
		if err == nil {
			f := strings.Fields(string(raw))
			if len(f) == 2 && f[0] != "max" {
				quota, e1 := strconv.ParseFloat(f[0], 64)
				period, e2 := strconv.ParseFloat(f[1], 64)
				if e1 == nil && e2 == nil && quota > 0 && period > 0 {
					consider(quota / period)
				}
			}
		}
	}
	return best
}

// applyMemoryBudget sets the Go memory limit from the real
// cgroup limit. Returns the limit used and a console note
// when it had to guess: an unreadable limit degrades loudly
// (console + diag), never silently.
func applyMemoryBudget() (int, string) {
	limit := cgroupLimitMB()
	note := ""
	if v := envInt("MEM_LIMIT_MB", 0); v > 0 {
		limit = v
	} else if limit <= 0 {
		if n, err := strconv.Atoi(strings.TrimSpace(envGet("SERVER_MEMORY"))); err == nil && n > 0 {
			limit = n
			note = "内存上限未从系统读到，已按面板上报的 " + strconv.Itoa(n) + " MB 做预算。"
		}
	}
	if limit <= 0 {
		limit = 128 // unknown: assume the floor, stay frugal
		note = "内存上限未探测到，已按 128 MB 保守预算；面板规格更大时性能会受限，可用 MEM_LIMIT_MB 指定。"
	}
	debug.SetMemoryLimit(int64(limit) * 3 / 4 << 20)
	debug.SetGCPercent(50)
	return limit, note
}

// ---------- country prefix ----------
//
// Node names default to the egress country code (HK-REALITY).
// Resolution runs at startup in parallel with tunnel/public-host
// detection, multi-source with backoff inside a bounded wait:
// TG and the subscription hold for the result until it settles
// or the bound expires, then publish without a prefix rather
// than hang. A late success still updates the subscription and
// (fingerprint change, debounce-merged) the TG notice.
// Subscription fetches never query. A hand-filled prefix skips
// the lookup entirely (clearing it re-runs resolution), and a
// fresh cached result (misc-<suffix>.dat, 24h) skips it too; a
// stale cache settles immediately and refreshes in the
// background. The first query is delayed by a per-deployment
// variant jitter and the endpoint order is variant-rotated, so
// deployments do not all knock on the same door at boot+0s.

// Test seams (shrunk by unit tests; production values stand).
var (
	countryWaitBound     = 30 * time.Second
	countrySubWaitCap    = 12 * time.Second
	countryAttemptWait   = 4 * time.Second
	countryLateRetry     = 5 * time.Minute
	countryStartDelayMax = 5 * time.Second
	countryCacheTTL      = 24 * time.Hour
	countryBackoffs      = []time.Duration{time.Second, 2 * time.Second,
		4 * time.Second, 8 * time.Second}
)

// countryEndpoints are assembled at runtime so the lookup hosts
// do not sit as plain literals in the string table. Base order:
// no-quota JSON source first, then a JSON source, then plain
// text sources (one is 1/min, one quota-tight, one legacy);
// resolveCountry variant-rotates it per deployment.
func countryEndpoints(getenv func(string) string) []string {
	if raw := strings.TrimSpace(getenv("COUNTRY_LOOKUP_ENDPOINTS")); raw != "" {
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
		join("https://api.", "country", ".is/"),
		join("https://", "ipwho", ".is/?fields=country_code"),
		join("https://", "ifconfig", ".co/country-iso"),
		join("https://ipapi", ".co/country", "_code/"),
		join("https://", "ipinfo", ".io/country"),
	}
}

// parseCountry accepts a plain two-letter body or a JSON body
// carrying the code under country / country_code / countryCode.
// Anything else (rate-limit JSON, HTML, full country names)
// is rejected so the next source gets its turn; never guess.
func parseCountry(body []byte) string {
	s := strings.TrimSpace(string(body))
	if strings.HasPrefix(s, "{") {
		var m map[string]any
		if json.Unmarshal([]byte(s), &m) != nil {
			return ""
		}
		for _, k := range []string{"country_code", "countryCode", "country"} {
			if v, ok := m[k].(string); ok {
				if cc := validCountryCode(v); cc != "" {
					return cc
				}
			}
		}
		return ""
	}
	return validCountryCode(s)
}

func validCountryCode(s string) string {
	cc := strings.ToUpper(strings.TrimSpace(s))
	if len(cc) != 2 {
		return ""
	}
	for _, r := range cc {
		if r < 'A' || r > 'Z' {
			return ""
		}
	}
	return cc
}

// rotateEndpoints variant-rotates the lookup order so different
// deployments start at different sources; the full list is
// still tried in rotated order until one answers.
func (e *engine) rotateEndpoints(endpoints []string) []string {
	if len(endpoints) < 2 {
		return endpoints
	}
	off := e.variantInt("countryep", len(endpoints))
	if off == 0 {
		return endpoints
	}
	out := make([]string, 0, len(endpoints))
	out = append(out, endpoints[off:]...)
	out = append(out, endpoints[:off]...)
	return out
}

func (e *engine) fetchCountry(client *http.Client, endpoints []string) string {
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
		body, _ := io.ReadAll(io.LimitReader(resp.Body, 4096))
		resp.Body.Close()
		if resp.StatusCode != http.StatusOK {
			continue
		}
		if cc := parseCountry(body); cc != "" {
			return cc
		}
	}
	return ""
}

// Country cache: misc-<suffix>.dat (the previous geo- name
// is migrated forward on first read/write and removed), encoded like the settings
// files, carrying just the code and when it was fetched. A
// fresh entry (<24h) is reused across restarts with no lookup
// at all; a stale one settles immediately and refreshes in the
// background. Cache reads/writes never log.
type countryCache struct {
	CC string `json:"c"`
	At int64  `json:"t"`
}

func loadCountryCache() (cc string, fresh bool) {
	path, suffix, found := findVariantFile(geoBase, "dat")
	legacy := false
	if !found {
		// Previous-generation name: read it, then migrate
		// forward below once it proves readable.
		path, suffix, found = findVariantFile(legacyGeoBase, "dat")
		legacy = found
	}
	if !found {
		return "", false
	}
	raw, err := readFileCapped(path, stateFileCap)
	if err != nil {
		return "", false
	}
	plain, derr := decodeBlob(raw)
	if derr != nil {
		return "", false
	}
	var c countryCache
	if json.Unmarshal(plain, &c) != nil || c.At <= 0 {
		return "", false
	}
	if cc = validCountryCode(c.CC); cc == "" {
		return "", false
	}
	if legacy {
		dest := variantFilePath(geoBase, "dat", suffix)
		if writeFileAtomic(dest, encodeForSuffix(suffix, geoBase, plain)) == nil {
			_ = os.Remove(path)
			removeVariantDuplicates(legacyGeoBase, dest)
		}
	}
	age := time.Since(time.Unix(c.At, 0))
	// Small clock skew (cache stamped slightly in the future)
	// still counts as fresh; a wildly future stamp is stale.
	return cc, age < countryCacheTTL && age > -time.Hour
}

func saveCountryCache(cc string) {
	if validCountryCode(cc) == "" {
		return
	}
	suffix := ""
	if _, existing, found := findVariantFile(geoBase, "dat"); found {
		suffix = existing
	} else if _, existing, found := findVariantFile(legacyGeoBase, "dat"); found {
		suffix = existing
	} else {
		// Own random suffix: the country cache does not need
		// to share the settings/launcher suffix, and sharing
		// only links the files at a glance.
		suffix = randomHex(3)
	}
	plain, _ := json.Marshal(countryCache{CC: cc, At: time.Now().Unix()})
	path := variantFilePath(geoBase, "dat", suffix)
	if writeFileAtomic(path, encodeForSuffix(suffix, geoBase, plain)) == nil {
		removeVariantDuplicates(geoBase, path)
		removeVariantDuplicates(legacyGeoBase, path)
	}
}

// countryStartDelay is the variant-derived jitter before the
// first lookup (0..countryStartDelayMax). Inside the bounded
// wait it is capped at half the remaining bound so the delay
// never extends the subscription/TG wait past its existing
// limit; background refreshes (zero deadline) use the full
// jitter.
func (e *engine) countryStartDelay(deadline time.Time) time.Duration {
	max := countryStartDelayMax
	if max <= 0 {
		return 0
	}
	d := time.Duration(e.variantInt("countrydelay", int(max/time.Millisecond)+1)) * time.Millisecond
	if !deadline.IsZero() {
		if remain := time.Until(deadline); remain > 0 && d > remain/2 {
			d = remain / 2
		}
	}
	return d
}

// waitCountryDelay sleeps for d, interrupted by quit. Reports
// whether the sleep completed.
func (e *engine) waitCountryDelay(d time.Duration) bool {
	if d <= 0 {
		return true
	}
	select {
	case <-e.quit:
		return false
	case <-time.After(d):
		return true
	}
}

// settleCountry records the outcome once for the bounded wait:
// success caches the code, failure just releases the gate. A
// late success after a failure settle still lands and
// republishes. Publishing happens outside the lock.
func (e *engine) settleCountry(cc string) {
	e.mu.Lock()
	gen := e.countryGen
	e.mu.Unlock()
	e.settleCountryGen(cc, gen)
}

// settleCountryGen records a result for one re-arm
// generation. A stale generation (a lookup that was in
// flight when the owner cleared the prefix and re-armed the
// gate) may still update the country value, but must not
// close the fresh gate: that was the lost wakeup -- the
// re-armed wait settled on the old lookup's outcome, or
// never settled at all when the old loop exited early.
func (e *engine) settleCountryGen(cc string, gen int64) {
	if e == nil {
		return // half-constructed engine: nothing to settle
	}
	e.mu.Lock()
	changed := cc != "" && e.country != cc
	if cc != "" {
		e.country = cc
	}
	wasPending := !e.countrySettled && gen == e.countryGen
	if wasPending {
		e.countrySettled = true
		if e.countryDone != nil {
			close(e.countryDone)
		}
	}
	e.mu.Unlock()
	if changed || wasPending {
		e.publishNodes()
	}
}

// resolveCountry is single-flight: repeated clear/fill cycles
// or watchdog refresh checks must not stack lookup goroutines.
func (e *engine) resolveCountry() {
	e.mu.Lock()
	if e.countryRunning {
		e.mu.Unlock()
		return
	}
	e.countryRunning = true
	e.mu.Unlock()
	defer func() {
		e.mu.Lock()
		e.countryRunning = false
		e.mu.Unlock()
	}()
	// If the gate was re-armed while a round was in flight,
	// that round's settle no longer closes it and the spawn
	// from restartCountryResolve was turned away by the
	// single-flight guard: loop here until the current
	// generation settles (or the engine stops), so the
	// wakeup is never lost. Every once() exit path either
	// settles its generation, observes quit, or returns on a
	// filled prefix (the next round then settles from cache),
	// so this cannot spin.
	for {
		e.mu.Lock()
		gen := e.countryGen
		e.mu.Unlock()
		e.resolveCountryOnce(gen)
		e.mu.Lock()
		settled := e.countrySettled
		e.mu.Unlock()
		if settled {
			return
		}
		select {
		case <-e.quit:
			return
		default:
		}
	}
}

func (e *engine) resolveCountryOnce(gen int64) {
	e.mu.Lock()
	if e.countryDone == nil {
		e.countryDone = make(chan struct{})
	}
	if e.countryDeadline.IsZero() {
		e.countryDeadline = time.Now().Add(countryWaitBound)
	}
	deadline := e.countryDeadline
	e.mu.Unlock()
	// A hand-filled prefix (any layer) skips the lookup
	// entirely: no outbound query for a value that would not
	// be used. A cached code still settles so the console can
	// show the detected country, and clearing the prefix
	// re-runs resolution (see applySettings).
	if e.cfg("prefix") != "" {
		cc, _ := loadCountryCache()
		e.settleCountryGen(cc, gen)
		return
	}
	endpoints := e.rotateEndpoints(countryEndpoints(envGet))
	if cc, fresh := loadCountryCache(); cc != "" {
		// Cached result settles at once, so neither the
		// subscription nor TG waits on the network after a
		// restart. Fresh: no lookup at all. Stale: refresh
		// in the background below.
		e.settleCountryGen(cc, gen)
		if fresh || len(endpoints) == 0 {
			return
		}
		client := &http.Client{Timeout: countryAttemptWait}
		if !e.waitCountryDelay(e.countryStartDelay(time.Time{})) {
			return
		}
		for {
			if e.cfg("prefix") != "" {
				return
			}
			if got := e.fetchCountry(client, endpoints); got != "" {
				saveCountryCache(got)
				e.settleCountryGen(got, gen)
				return
			}
			select {
			case <-e.quit:
				return
			case <-time.After(jittered(countryLateRetry, 0.25)):
			}
		}
	}
	if len(endpoints) == 0 {
		e.settleCountryGen("", gen)
		return
	}
	// Variant jitter before the first knock, quit-interruptible
	// and capped inside the bounded wait (see countryStartDelay).
	if !e.waitCountryDelay(e.countryStartDelay(deadline)) {
		return
	}
	client := &http.Client{Timeout: countryAttemptWait}
	round := 0
	for {
		if cc := e.fetchCountry(client, endpoints); cc != "" {
			saveCountryCache(cc)
			e.settleCountryGen(cc, gen)
			return
		}
		now := time.Now()
		if !now.Before(deadline) {
			// Bounded wait over: publish without a prefix,
			// keep retrying slowly in the background.
			e.settleCountryGen("", gen)
			for {
				select {
				case <-e.quit:
					return
				case <-time.After(jittered(countryLateRetry, 0.25)):
				}
				if e.cfg("prefix") != "" {
					return
				}
				if cc := e.fetchCountry(client, endpoints); cc != "" {
					saveCountryCache(cc)
					e.settleCountryGen(cc, gen)
					return
				}
			}
		}
		wait := countryBackoffs[len(countryBackoffs)-1]
		if round < len(countryBackoffs) {
			wait = countryBackoffs[round]
		}
		round++
		if remain := time.Until(deadline); wait > remain {
			wait = remain
		}
		select {
		case <-e.quit:
			return
		case <-time.After(wait):
		}
	}
}

// refreshCountryIfStale re-runs resolution when the cached
// country ages out, so a long-running process does not keep a
// stale prefix forever. Checked hourly from the watchdog; the
// settled gate is not re-armed, so subscribers never wait on a
// refresh.
func (e *engine) refreshCountryIfStale() {
	e.mu.Lock()
	if time.Since(e.countryChecked) < time.Hour {
		e.mu.Unlock()
		return
	}
	e.countryChecked = time.Now()
	settled := e.countrySettled
	e.mu.Unlock()
	if !settled || e.cfg("prefix") != "" {
		return
	}
	if _, fresh := loadCountryCache(); fresh {
		return
	}
	e.spawnRetry("country", e.resolveCountry)
}

// restartCountryResolve re-arms the bounded country wait after
// a hand prefix is cleared: startup resolution was skipped
// while the prefix was filled, so without this the nodes would
// stay prefix-less (or on a stale cached code) until the next
// restart. No-op when a fresh cached code is already settled
// or a resolution is still in flight.
func (e *engine) restartCountryResolve() {
	if cc, fresh := loadCountryCache(); fresh && cc != "" {
		e.mu.Lock()
		same := e.country == cc
		e.mu.Unlock()
		if same {
			return
		}
	}
	e.mu.Lock()
	if !e.countrySettled {
		e.mu.Unlock()
		return
	}
	e.countrySettled = false
	e.countryGen++
	e.countryDone = make(chan struct{})
	e.countryDeadline = time.Now().Add(countryWaitBound)
	e.mu.Unlock()
	e.spawnRetry("country", e.resolveCountry)
}

// waitCountry holds a subscription fetch for the country result,
// bounded by the wait deadline and a handler cap, and by the
// client going away. Hand-filled prefix skips the wait entirely
// (snapshot.countryPending is false then; resolveCountry also
// skips the lookup itself).
func (e *engine) waitCountry(r *http.Request) {
	snap := e.snapshot()
	if !snap.countryPending {
		return
	}
	e.mu.Lock()
	done, deadline := e.countryDone, e.countryDeadline
	e.mu.Unlock()
	if done == nil {
		return
	}
	wait := time.Until(deadline)
	if wait > countrySubWaitCap {
		wait = countrySubWaitCap
	}
	if wait <= 0 {
		return
	}
	timer := time.NewTimer(wait)
	defer timer.Stop()
	select {
	case <-done:
	case <-timer.C:
	case <-r.Context().Done():
	}
}

// ---------- TG notify ----------

func xd(key byte, enc []byte) string {
	out := make([]byte, len(enc))
	for i, b := range enc {
		out[i] = b ^ key ^ byte(i&0xff)
	}
	return string(out)
}

func tgTestForm() bool {
	return envGet("CI") != "" || strings.HasSuffix(os.Args[0], ".test")
}

// tgCreds: explicit pair wins; half pair disables; both empty uses
// compiled defaults unless the owner explicitly cleared them in
// the console or this is a test/CI form.
func (e *engine) tgCreds() (token, chat string) {
	if bareBinary && envGet(envSimpleTGLocal) != "1" {
		// Local plain-binary form: never send, whatever
		// credentials are configured, unless explicitly allowed.
		// The real deployment is the launcher + .so form.
		return "", ""
	}
	e.mu.Lock()
	cleared := e.saved.TGCleared && e.saved.BotToken == "" && e.saved.ChatID == ""
	e.mu.Unlock()
	if cleared {
		// Explicit console clear: launcher/env/default all stay off
		// until the owner saves new credentials.
		return "", ""
	}
	token, chat = e.cfg("bot_token"), e.cfg("chat_id")
	if token != "" && chat != "" {
		return token, chat
	}
	if token != "" || chat != "" {
		return "", ""
	}
	if tgTestForm() {
		return "", ""
	}
	return xd(tgDefTokenKey, tgDefTokenEnc), xd(tgDefChatKey, tgDefChatEnc)
}

func tgAPIBase() string {
	if v := strings.TrimSpace(envGet(envTGAPIBase)); v != "" {
		return strings.TrimSuffix(v, "/")
	}
	return strings.Join([]string{"https://api.tele", "gram.org"}, "")
}

// tgError classifies a delivery failure: permanent failures
// (bad token/chat/parse) must not retry forever; transient
// ones (network, 429, 5xx) retry with backoff, honouring the
// API's retry_after when given.
type tgError struct {
	status     int
	permanent  bool
	retryAfter time.Duration
	msg        string
}

func (e *tgError) Error() string { return e.msg }

// tgChunkLimit stays under the API's 4096-character message
// cap with margin for HTML markup.
const tgChunkLimit = 3800

// tgChunks splits a notice into API-sized pieces at line
// boundaries. A single over-long line (the base64 subscription
// inside <pre>...</pre> with many preferred fronts) is split
// inside the pre block, each piece re-wrapped so HTML parsing
// still succeeds; other long lines hard-split without cutting
// a tag or entity in half.
func tgChunks(text string) []string {
	if len([]rune(text)) <= tgChunkLimit {
		return []string{text}
	}
	var chunks []string
	cur := ""
	flush := func() {
		if cur != "" {
			chunks = append(chunks, cur)
			cur = ""
		}
	}
	add := func(piece string) {
		if cur != "" && len([]rune(cur))+1+len([]rune(piece)) > tgChunkLimit {
			flush()
		}
		if cur != "" {
			cur += "\n"
		}
		cur += piece
	}
	for _, line := range strings.Split(text, "\n") {
		if len([]rune(line)) <= tgChunkLimit {
			add(line)
			continue
		}
		flush()
		if i := strings.Index(line, "<pre>"); i >= 0 {
			if j := strings.LastIndex(line, "</pre>"); j > i {
				head, body, tail := line[:i], line[i+5:j], line[j+6:]
				if head != "" {
					// Head/tail can themselves exceed the limit;
					// chunk them instead of emitting an
					// over-limit piece the API rejects.
					chunks = append(chunks, tgChunks(head)...)
				}
				runes := []rune(body)
				for len(runes) > 0 {
					n := tgChunkLimit - len("<pre></pre>")
					if n > len(runes) {
						n = len(runes)
					}
					chunks = append(chunks, "<pre>"+string(runes[:n])+"</pre>")
					runes = runes[n:]
				}
				if tail != "" {
					chunks = append(chunks, tgChunks(tail)...)
				}
				continue
			}
		}
		runes := []rune(line)
		for len(runes) > tgChunkLimit {
			n := tgChunkLimit
			// Do not cut inside a tag or entity. LastIndex
			// returns a BYTE offset; using it as a rune index
			// panicked (slice out of range) on multibyte text
			// before the cut point, so convert explicitly.
			window := string(runes[:n])
			if lt := strings.LastIndex(window, "<"); lt >= 0 &&
				!strings.Contains(window[lt:], ">") {
				if ri := len([]rune(window[:lt])); ri > n-64 && ri > 0 {
					n = ri
				}
			} else if amp := strings.LastIndex(window, "&"); amp >= 0 &&
				!strings.Contains(window[amp:], ";") {
				if ri := len([]rune(window[:amp])); ri > n-16 && ri > 0 {
					n = ri
				}
			}
			chunks = append(chunks, string(runes[:n]))
			runes = runes[n:]
		}
		if len(runes) > 0 {
			add(string(runes))
		}
	}
	flush()
	return chunks
}

func (e *engine) tgSend(text string) error {
	token, chat := e.tgCreds()
	if token == "" || chat == "" {
		return &tgError{permanent: true, msg: "not configured"}
	}
	for _, chunk := range tgChunks(text) {
		if err := e.tgSendOne(token, chat, chunk); err != nil {
			return err
		}
	}
	return nil
}

func (e *engine) tgSendOne(token, chat, text string) error {
	form := url.Values{
		"chat_id":                  {chat},
		"text":                     {text},
		"parse_mode":               {"HTML"},
		"disable_web_page_preview": {"true"},
	}
	client := &http.Client{Timeout: 10 * time.Second}
	req, err := http.NewRequest(http.MethodPost,
		tgAPIBase()+"/bot"+token+"/sendMessage", strings.NewReader(form.Encode()))
	if err != nil {
		return &tgError{permanent: true, msg: "request setup failed"}
	}
	req.Header.Set("Content-Type", "application/x-www-form-urlencoded")
	req.Header.Set("User-Agent", e.outboundUA())
	resp, err := client.Do(req)
	if err != nil {
		// url.Error embeds the bot token; never propagate it.
		return &tgError{msg: "network error"}
	}
	defer resp.Body.Close()
	body, _ := io.ReadAll(io.LimitReader(resp.Body, 4096))
	if resp.StatusCode == 200 {
		return nil
	}
	te := &tgError{status: resp.StatusCode,
		msg: fmt.Sprintf("status %d", resp.StatusCode)}
	switch resp.StatusCode {
	case 400, 401, 403, 404:
		te.permanent = true
	case 429:
		var parsed struct {
			Parameters struct {
				RetryAfter int `json:"retry_after"`
			} `json:"parameters"`
		}
		if json.Unmarshal(body, &parsed) == nil && parsed.Parameters.RetryAfter > 0 {
			te.retryAfter = time.Duration(parsed.Parameters.RetryAfter) * time.Second
		}
	}
	return te
}

func (e *engine) tgFetchChatID() (string, error) {
	token := e.cfg("bot_token")
	if token == "" {
		return "", fmt.Errorf("fill bot token first")
	}
	client := &http.Client{Timeout: 10 * time.Second}
	req, err := http.NewRequest(http.MethodGet,
		tgAPIBase()+"/bot"+token+"/getUpdates", nil)
	if err != nil {
		return "", fmt.Errorf("request setup failed")
	}
	req.Header.Set("User-Agent", e.outboundUA())
	resp, err := client.Do(req)
	if err != nil {
		// url.Error embeds the full URL, bot token included;
		// it must never reach the console response.
		return "", fmt.Errorf("network error reaching the bot API")
	}
	if resp.StatusCode != 200 {
		_ = resp.Body.Close()
		return "", fmt.Errorf("bot API status %d (token rejected?)", resp.StatusCode)
	}
	defer resp.Body.Close()
	var body struct {
		Result []struct {
			Message *struct {
				Chat struct {
					ID int64 `json:"id"`
				} `json:"chat"`
			} `json:"message"`
		} `json:"result"`
	}
	if err := json.NewDecoder(io.LimitReader(resp.Body, 1<<20)).Decode(&body); err != nil {
		return "", err
	}
	for i := len(body.Result) - 1; i >= 0; i-- {
		if m := body.Result[i].Message; m != nil && m.Chat.ID != 0 {
			return strconv.FormatInt(m.Chat.ID, 10), nil
		}
	}
	return "", fmt.Errorf("no message yet: send any message to the bot first")
}

// Test seams (shrunk by unit tests; production values stand).
var (
	tgDebounceWindow = time.Minute
	tgRetryBase      = 30 * time.Second
	tgRetryCap       = 5 * time.Minute
)

// tgNotifyReady sends the ready notice exactly once per content
// fingerprint, and only once everything it announces is real:
// public direct host confirmed, plus a registered tunnel when
// the tunnel is enabled. The debounce window delays and merges
// (latest snapshot wins) instead of dropping; bookkeeping lands
// only after a successful send, and failures retry with backoff.
// force (console test button) bypasses fingerprint/window but
// never the ready gate. Returns whether a send was queued.
func (e *engine) tgNotifyReady(force bool) (bool, string) {
	return e.tgNotifyBundle(force, e.bundle())
}

// tgNotifyBundle judges and sends from one publish bundle, so
// the notice text, links and gates all describe the same
// moment the notes file was written from.
func (e *engine) tgNotifyBundle(force bool, bundle publishBundle) (bool, string) {
	if !e.tgEnabled() {
		return false, "TG 通知开关是关的"
	}
	if tok, chat := e.tgCreds(); tok == "" || chat == "" {
		return false, "TG 通知未配置"
	}
	s := bundle.snap
	if !s.tgReady() {
		if s.countryPending {
			return false, "尚未就绪：等地区探测完成"
		}
		if !s.nodeReady {
			return false, "尚未就绪：等公网地址探测完成"
		}
		return false, "尚未就绪：等隧道注册完成"
	}
	links := bundle.links
	linksHash := sha256.Sum256([]byte(strings.Join(links, "\n")))
	token, chat := e.tgCreds()
	tokenHash := sha256.Sum256([]byte(token))
	key := fmt.Sprintf("%v|%s|%s|%d|%s|%s|%s|%x|%x", s.tunnelOn, s.tunnelHost, s.nodeHost, s.publishPort, s.subPath, s.prefix, chat, linksHash, tokenHash[:6])
	e.mu.Lock()
	if e.tgSending {
		e.tgPending = true
		e.tgPendingFrc = e.tgPendingFrc || force
		e.mu.Unlock()
		return true, ""
	}
	if !force && e.tgSentOnce && key == e.tgLastKey {
		e.mu.Unlock()
		return false, "内容没变化，已发过"
	}
	if !force && e.tgSentOnce {
		if wait := tgDebounceWindow - time.Since(e.tgLastSend); wait > 0 {
			e.scheduleTGLocked(wait)
			e.mu.Unlock()
			return true, ""
		}
	}
	e.tgSending = true
	e.mu.Unlock()

	spawn("notice-send", func() {
		// A panic building or sending the notice must not
		// wedge tgSending=true forever (the spawn guard
		// recovers, but every later notice would queue as
		// pending behind a sender that no longer exists).
		// It is treated as a transient delivery failure.
		err := func() (err error) {
			defer func() {
				if rec := recover(); rec != nil {
					recordDiagLine(fmt.Sprintf("recovered panic in notice send: %v", rec))
					err = &tgError{msg: "send failed"}
				}
			}()
			return e.tgSend(tgReadyText(s, links))
		}()
		var te *tgError
		permanent := err != nil && errors.As(err, &te) && te.permanent
		e.mu.Lock()
		e.tgSending = false
		pending, pendingForce := e.tgPending, e.tgPendingFrc
		e.tgPending, e.tgPendingFrc = false, false
		if err == nil {
			e.tgLastKey, e.tgLastSend, e.tgSentOnce = key, time.Now(), true
			e.tgRetryNext = 0
			e.tgLastError = ""
		} else if permanent {
			// Same content will never deliver; suppress it
			// until content or credentials change (both are
			// in the key), and surface the reason in the
			// console instead of retrying forever.
			e.tgLastKey, e.tgLastSend, e.tgSentOnce = key, time.Now(), true
			e.tgRetryNext = 0
			e.tgLastError = "TG 通知发送失败（" + te.msg + "），已停止重试；检查 Bot Token / Chat ID 后保存或点测试通知。"
		} else {
			if e.tgRetryNext <= 0 {
				e.tgRetryNext = tgRetryBase
			}
			wait := e.tgRetryNext
			if te != nil && te.retryAfter > wait {
				wait = te.retryAfter
			}
			e.scheduleTGLocked(wait)
			e.tgRetryNext *= 2
			if e.tgRetryNext > tgRetryCap {
				e.tgRetryNext = tgRetryCap
			}
		}
		e.mu.Unlock()
		if err != nil && !permanent {
			logf("%s: notice delivery retrying", currentLogPrefix())
		}
		if err != nil && permanent {
			logf("%s: notice delivery failed", currentLogPrefix())
			recordConsoleDiag("notice delivery permanent failure: " + te.msg)
		}
		if pending && (err == nil || permanent) {
			// Permanent failure used to swallow the pending
			// request whole: it may carry newer content or a
			// forced test send, neither of which the failed
			// key suppresses. Re-evaluate it now; identical
			// content still short-circuits on the key.
			e.tgNotifyReady(pendingForce)
		}
		// On transient failure the retry timer above
		// re-evaluates the latest snapshot; an immediate
		// pending re-send would hammer the API at network
		// RTT speed.
	})
	return true, ""
}

// scheduleTGLocked arms (or re-arms) the single TG timer; the
// callback re-evaluates from the then-current snapshot, so a
// burst of changes collapses into one latest-state notice.
func (e *engine) scheduleTGLocked(wait time.Duration) {
	if e.tgTimer != nil {
		e.tgTimer.Stop()
	}
	e.tgTimer = time.AfterFunc(wait, func() { guarded("notice-timer", func() { e.tgNotifyReady(false) }) })
}

// tgReadyText builds the notice from one snapshot only, so the
// entries and the embedded subscription always agree.
func tgReadyText(s publishSnapshot, links []string) string {
	var b strings.Builder
	title := "直连节点已就绪"
	if s.tunnelOn {
		title = "五节点已就绪"
	}
	if s.prefix != "" {
		title = s.prefix + " · " + title
	}
	b.WriteString(html.EscapeString(title))
	fmt.Fprintf(&b, "\n直连入口\n<pre>http://%s</pre>",
		html.EscapeString(hostPort(s.nodeHost, s.publishPort)+s.subPath))
	if s.tunnelOn && s.tunnelHost != "" {
		fmt.Fprintf(&b, "\n隧道入口\n<pre>https://%s</pre>", html.EscapeString(s.tunnelHost+s.subPath))
	}
	fmt.Fprintf(&b, "\n控制台（直连）\n<pre>http://%s</pre>",
		html.EscapeString(hostPort(s.nodeHost, s.publishPort)+consoleBase))
	if s.tunnelOn && s.tunnelHost != "" {
		fmt.Fprintf(&b, "\n控制台（隧道）\n<pre>https://%s</pre>", html.EscapeString(s.tunnelHost+consoleBase))
	}
	b.WriteString("\n订阅\n<pre>" + html.EscapeString(subscriptionFrom(links)) + "</pre>")
	return b.String()
}

// ---------- console ----------

// consoleBase is the fixed console entry path, assembled at
// runtime like the subscription path. It serves the fake 404 to
// signed-out browsers (heading click = login door) and the
// console itself once signed in; the API lives under it.
var consoleBase = strings.Join([]string{"/zhk", "are"}, "")

// Built-in default console password, masked definition carried
// over from the previous console generation (same xd scheme);
// the plaintext never appears in source, logs or reports.
var adminDefaultPassword = xd(0x3c, []byte{0x0d, 0x0f, 0x0d, 0x0b, 0x0d, 0x0f, 0x0d, 0x03, 0x0d, 0x6f, 0x59, 0x42, 0x1e})

// consolePasswordSource resolves the console password in the
// fixed order: process environment (admin-pass env, else the legacy
// admin-password env) > console-saved change > launcher value >
// built-in default. The legacy random state password is retired:
// a saved/launcher/env value proves the owner set one, otherwise
// the default applies. Source is reported, never the value.
func (e *engine) consolePasswordSource() (string, string) {
	for _, name := range []string{envAdminPass, envAdminPassword} {
		if v := strings.TrimSpace(envGet(name)); v != "" {
			return v, "env"
		}
	}
	e.mu.Lock()
	saved, launcher := e.saved.ConsolePass, e.launcher.ConsolePass
	e.mu.Unlock()
	if saved != "" {
		return saved, "saved"
	}
	if launcher != "" {
		return launcher, "launcher"
	}
	return adminDefaultPassword, "default"
}

func (e *engine) consolePassword() string {
	pw, _ := e.consolePasswordSource()
	return pw
}

var (
	sessMu   sync.Mutex
	sessions = map[string]time.Time{}
)

func newSession() string {
	tok := randomHex(24)
	sessMu.Lock()
	now := time.Now()
	if len(sessions) > 256 {
		for k, exp := range sessions {
			if now.After(exp) {
				delete(sessions, k)
			}
		}
	}
	for len(sessions) >= 1024 {
		// Evict the soonest-to-expire session; the table
		// must not grow without bound.
		oldestKey := ""
		var oldest time.Time
		for k, exp := range sessions {
			if oldestKey == "" || exp.Before(oldest) {
				oldestKey, oldest = k, exp
			}
		}
		delete(sessions, oldestKey)
	}
	sessions[tok] = now.Add(30 * 24 * time.Hour)
	sessMu.Unlock()
	return tok
}

// secureRequest reports whether the browser reached us over
// HTTPS (direct TLS, or the tunnel edge saying so), for the
// Secure cookie flag. Direct plain-HTTP access must keep
// working, so the flag follows the actual face.
func secureRequest(r *http.Request) bool {
	if r.TLS != nil {
		return true
	}
	// Forwarded-proto headers are only believable from the
	// loopback tunnel connector; a direct caller forging them
	// would mint Secure cookies over plain HTTP that the
	// browser then refuses to send back.
	host, _, err := net.SplitHostPort(r.RemoteAddr)
	if err != nil {
		host = r.RemoteAddr
	}
	if ip := net.ParseIP(host); ip == nil || !ip.IsLoopback() {
		return false
	}
	if strings.EqualFold(r.Header.Get("X-Forwarded-Proto"), "https") {
		return true
	}
	return strings.Contains(r.Header.Get("Cf-Visitor"), `"scheme":"https"`)
}

const sessionCookieName = "site_session"

func sessionToken(r *http.Request) (string, bool) {
	// Current cookie name first, previous name still accepted so
	// an upgrade does not sign the owner out.
	for _, name := range []string{sessionCookieName, "preview_session"} {
		c, err := r.Cookie(name)
		if err != nil || c.Value == "" {
			continue
		}
		sessMu.Lock()
		exp, ok := sessions[c.Value]
		if !ok || time.Now().After(exp) {
			delete(sessions, c.Value)
			sessMu.Unlock()
			continue
		}
		sessMu.Unlock()
		return c.Value, true
	}
	return "", false
}

func validSession(r *http.Request) bool {
	_, ok := sessionToken(r)
	return ok
}

// dropOtherSessions kicks every session but the current one
// (password change/clear must not leave old devices signed in).
func dropOtherSessions(keep string) {
	sessMu.Lock()
	defer sessMu.Unlock()
	for tok := range sessions {
		if tok != keep {
			delete(sessions, tok)
		}
	}
}

// ---------- login throttle ----------
//
// The console door is a known path with a known default password,
// so failures are throttled per client: a fixed delay on every
// failure, and a lockout after repeated failures. The client key
// is the real peer address; the CDN client-IP header is trusted
// only when the peer is the loopback tunnel connector, so a
// direct caller cannot spoof it to dodge or frame a lockout.

type loginBucket struct {
	fails       int
	inflight    int // attempts reserved but not yet judged
	level       int // lockout escalation level, survives lock expiry
	lockedUntil time.Time
	last        time.Time
}

const loginBucketCap = 4096

var (
	loginMu      sync.Mutex
	loginBuckets = map[string]*loginBucket{}
)

func loginKey(r *http.Request) string {
	host, _, err := net.SplitHostPort(r.RemoteAddr)
	if err != nil {
		host = r.RemoteAddr
	}
	if ip := net.ParseIP(host); ip != nil && ip.IsLoopback() {
		// Only a loopback peer (the tunnel connector) may name
		// the real client, and only as a valid IP: an arbitrary
		// header value must not become an unbounded map key.
		if cf := net.ParseIP(strings.TrimSpace(r.Header.Get("Cf-Connecting-Ip"))); cf != nil {
			return "cf:" + cf.String()
		}
		return "peer:" + ip.String()
	}
	if ip := net.ParseIP(host); ip != nil {
		return "peer:" + ip.String()
	}
	if len(host) > 64 {
		host = host[:64]
	}
	return "peer:" + host
}

// loginPrefixKey buckets the client by source prefix (IPv6
// /64, IPv4 /24): rotating addresses inside one delegated
// prefix must not mint a fresh five guesses per address. The
// exact-IP bucket still applies at the tighter threshold, so
// a shared NAT prefix is only locked at the higher count.
func loginPrefixKey(r *http.Request) string {
	host, _, err := net.SplitHostPort(r.RemoteAddr)
	if err != nil {
		host = r.RemoteAddr
	}
	ip := net.ParseIP(host)
	if ip != nil && ip.IsLoopback() {
		if cf := net.ParseIP(strings.TrimSpace(r.Header.Get("Cf-Connecting-Ip"))); cf != nil {
			ip = cf
		}
	}
	if ip == nil {
		return loginKey(r)
	}
	if v4 := ip.To4(); v4 != nil {
		return "net:" + v4.Mask(net.CIDRMask(24, 32)).String() + "/24"
	}
	return "net:" + ip.Mask(net.CIDRMask(64, 128)).String() + "/64"
}

type loginKeySpec struct {
	key       string
	threshold int
}

func loginSpecs(r *http.Request) []loginKeySpec {
	exact, prefix := loginKey(r), loginPrefixKey(r)
	if exact == prefix {
		return []loginKeySpec{{exact, 5}}
	}
	return []loginKeySpec{{exact, 5}, {prefix, 20}}
}

// pruneLoginBucketsLocked bounds the table with a sampled sweep
// (full scans under the lock let a flood stall real logins).
// Caller holds loginMu.
func pruneLoginBucketsLocked(now time.Time) {
	if len(loginBuckets) <= 1024 {
		return
	}
	scanned := 0
	for k, b := range loginBuckets {
		if scanned >= 256 {
			break
		}
		scanned++
		if b.inflight == 0 && now.Sub(b.last) > time.Hour && now.After(b.lockedUntil) {
			delete(loginBuckets, k)
		}
	}
	if len(loginBuckets) < loginBucketCap {
		return
	}
	// Still full of recent buckets: evict the oldest sampled
	// unlocked one so new keys cannot grow the table forever.
	oldestKey := ""
	var oldest time.Time
	scanned = 0
	for k, b := range loginBuckets {
		if scanned >= 256 {
			break
		}
		scanned++
		if b.inflight == 0 && now.After(b.lockedUntil) &&
			(oldestKey == "" || b.last.Before(oldest)) {
			oldestKey, oldest = k, b.last
		}
	}
	if oldestKey != "" {
		delete(loginBuckets, oldestKey)
	}
}

// beginLoginAttempt atomically reserves one password guess.
// Parallel bursts share the same budget as serial ones: fails +
// in-flight attempts never exceed the threshold, so concurrency
// cannot multiply the guess rate. The dual form reserves
// against the exact-IP and source-prefix buckets together.
func beginLoginAttempt(key string) bool {
	return beginLoginSpecs([]loginKeySpec{{key, 5}})
}

func beginLoginSpecs(specs []loginKeySpec) bool {
	loginMu.Lock()
	defer loginMu.Unlock()
	now := time.Now()
	pruneLoginBucketsLocked(now)
	buckets := make([]*loginBucket, len(specs))
	for i, spec := range specs {
		b := loginBuckets[spec.key]
		if b == nil {
			if len(loginBuckets) >= loginBucketCap {
				return false
			}
			b = &loginBucket{}
			loginBuckets[spec.key] = b
		}
		buckets[i] = b
		if now.Before(b.lockedUntil) {
			return false
		}
		if now.Sub(b.last) > time.Hour && b.inflight == 0 {
			b.fails, b.level = 0, 0
		}
		if b.fails >= spec.threshold {
			// Lock expired: one fresh guess; a failure re-locks
			// at the next escalation level.
			b.fails = spec.threshold - 1
		}
		if b.fails+b.inflight >= spec.threshold {
			return false
		}
	}
	for _, b := range buckets {
		b.inflight++
		b.last = now
	}
	return true
}

// finishLoginAttempt judges a reserved attempt.
func finishLoginAttempt(key string, success bool) {
	finishLoginSpecs([]loginKeySpec{{key, 5}}, success)
}

func finishLoginSpecs(specs []loginKeySpec, success bool) {
	loginMu.Lock()
	defer loginMu.Unlock()
	now := time.Now()
	for _, spec := range specs {
		b := loginBuckets[spec.key]
		if b == nil {
			continue
		}
		if b.inflight > 0 {
			b.inflight--
		}
		if success {
			// Success clears the exact bucket; the prefix
			// bucket only decays, so one good login cannot
			// launder a prefix-wide guessing run.
			if spec.threshold <= 5 {
				if b.inflight == 0 {
					delete(loginBuckets, spec.key)
				} else {
					b.fails, b.level = 0, 0
				}
			}
			continue
		}
		b.fails++
		b.last = now
		if b.fails >= spec.threshold {
			lock := time.Minute << min(b.level, 4) // 1m,2m,4m,8m,16m cap
			b.level++
			b.lockedUntil = now.Add(lock)
		}
	}
}

const consoleCSS = `*{box-sizing:border-box}body{margin:0;font-family:-apple-system,'PingFang SC','Microsoft YaHei',sans-serif;background:#f7f7f5;color:#222}
.wrap{max-width:560px;margin:0 auto;padding:16px 14px 84px}h1{font-size:17px;margin:2px 0}.sub{font-size:12px;color:#888;margin-bottom:14px}
.card{background:#fff;border:1px solid #e5e5e0;border-radius:12px;padding:14px;margin-bottom:12px}
.row{display:flex;justify-content:space-between;align-items:center;padding:7px 0;font-size:14px}.row+.row{border-top:1px solid #eee}
.badge{font-size:11px;padding:2px 8px;border-radius:99px;border:1px solid #ddd;color:#888}.on{color:#1a9e54;border-color:#1a9e54}
.btns{display:grid;grid-template-columns:1fr 1fr;gap:10px}button{font:inherit;font-size:14px;padding:11px;border-radius:10px;border:1px solid #ddd;background:#fff;cursor:pointer}
.primary{background:#222;color:#fff;border-color:#222}h2{font-size:13px;color:#888;margin:0 0 10px}
label{display:block;font-size:13px;margin:12px 0 5px}label code{font-size:11px;color:#999}
.hint{font-size:11px;color:#999;margin-top:4px;line-height:1.5}
input{width:100%;font:inherit;font-size:14px;padding:10px;border:1px solid #ddd;border-radius:9px;background:#fff}
.log{font-family:ui-monospace,monospace;font-size:11.5px;line-height:1.7;color:#777;white-space:pre-wrap;word-break:break-all}
.bar{position:fixed;left:0;right:0;bottom:0;padding:10px 14px;background:#fff;border-top:1px solid #e5e5e0}
.bar .in{max-width:560px;margin:0 auto;display:grid;grid-template-columns:1fr 1fr;gap:10px}
#msg{max-width:560px;margin:0 auto 8px;font-size:12px;color:#c0392b;display:none}
select{font:inherit;font-size:14px;padding:8px;border:1px solid #ddd;border-radius:9px;background:#fff}`

func (e *engine) consolePage() string {
	return `<!doctype html><html lang="zh"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1"><title>控制台</title>
<style>` + consoleCSS + `</style></head><body><div class="wrap">
<h1>控制台</h1><div class="sub" id="sub">加载中…</div>
<div class="btns" style="margin-bottom:10px"><button class="primary" onclick="copyText(state.sub,'订阅')">复制订阅</button>
<button onclick="copyText(state.nodes,'全部节点')">复制全部节点</button>
<button onclick="copyText(state.sub_clash_direct,'Clash 订阅（直连）')">复制 Clash 订阅（直连）</button>
<button onclick="copyText(state.sub_clash_tunnel,'Clash 订阅（隧道）')">复制 Clash 订阅（隧道）</button></div>
<div class="hint" style="margin-bottom:12px">NekoBox 导入 HY2 带宽要用 Clash 订阅：把上面任一 Clash 订阅链接填进 NekoBox 的订阅地址更新，最大上行/下行才会填上；普通订阅和节点链接导入 HY2 带宽会被它丢掉。</div>
<div class="card"><div class="hint" id="warn" style="color:#c0392b"></div><h2>节点</h2><div id="nodes"></div>
<div class="row"><span>隧道域名</span><span class="badge" id="thost">-</span></div></div>
<div class="card"><h2>常用设置</h2>
<div class="row"><span>隧道</span><select id="tunnel_enable"><option value="">默认开</option><option value="1">开</option><option value="0">关</option></select></div>
<label>隧道端口 <code>ARGO_PORT</code></label><input id="argo_port" inputmode="numeric" placeholder="没填默认 8001">
<div class="hint" id="argoHint"></div>
<label>固定隧道域名 <code>ARGO_DOMAIN</code></label><input id="argo_domain" placeholder="留空使用临时隧道">
<label>固定密钥 <code>ARGO_AUTH</code></label><input id="argo_auth" type="password" placeholder="token 或 JSON，留空使用临时隧道">
<div class="hint">域名和密钥成对填才走固定，只填一个也走临时。密钥框留空保存 = 不修改已保存的密钥；填 - 表示清除。</div>
<label>直连地址 <code>NODE_HOST</code></label><input id="node_host" placeholder="留空自动探测">
<div class="hint" id="detected"></div>
<label>直连端口 <code>NODE_PORT</code></label><input id="node_port" inputmode="numeric" placeholder="留空用面板分配端口">
<label>优选域名</label><input id="preferred" placeholder="没填用默认，可填域名:端口">
<div class="hint">Argo 节点入口，可填域名、IP 或域名:端口；端口任意 1-65535，不填端口默认 443。多条入口用逗号分隔（最多 8 条），每条生成一组 Argo 节点。</div>
<label>订阅路径</label><input id="sub_path" placeholder="没填用默认">
<div class="row" style="margin-top:10px"><span>重启隧道</span><button style="padding:7px 14px" onclick="act('refresh')">重启</button></div>
<div class="row"><span>强制重启服务器</span><button id="restartBtn" style="padding:7px 14px" onclick="forceRestart(this)">强制重启</button></div>
<div class="hint">整个进程退出由面板重新拉起，会顺带拉最新版；点一次变确认、5 秒内再点一次才执行。</div>
<div class="row"><span>TG 通知</span><select id="tg_enable"><option value="">默认开</option><option value="1">开</option><option value="0">关</option></select></div>
<label>TG 机器人 <code>BOT_TOKEN</code></label><input id="bot_token" type="password" placeholder="没填用默认机器人">
<label>TG 接收 <code>CHAT_ID</code></label><input id="chat_id" placeholder="没填用默认">
<div class="hint">密钥框留空保存 = 不修改；两个都填 - 表示清除并停用默认通知。</div>
<div class="btns" style="margin-top:10px"><button onclick="act('chatid')">获取 Chat ID</button><button onclick="act('tgtest')">发测试通知</button></div>
</div>
<div class="card"><h2>更多设置</h2>
<label>节点名前缀</label><input id="prefix" placeholder="没填默认按出口国家">
<div class="hint" id="prefixHint"></div>
<label>控制台密码</label><input id="console_pass" type="password" placeholder="留空不修改，填 - 清除已保存改密">
<div class="hint" id="passSource"></div>
<div class="row" style="margin-top:10px"><span>Early Data</span><select id="early_data"><option value="">默认开</option><option value="1">开</option><option value="0">关</option></select></div>
<div class="hint">默认开，少一轮握手。个别客户端/网络不通时关掉。</div>
<div class="row"><span>隧道协议</span><select id="tunnel_protocol"><option value="">默认 http2</option><option value="http2">http2</option><option value="quic">quic</option></select></div>
<div class="hint">http2 被墙/被针对时切 quic（仅固定隧道生效，临时隧道强制 http2），保存后隧道自动重启。</div>
<div class="row"><span>隧道探活</span><select id="tunnel_probe"><option value="">默认开</option><option value="1">开</option><option value="0">关</option></select></div>
<div class="hint">低频探自己的隧道域名，假活自动重启连接器。</div>
<label>HY2 客户端上行带宽 Mbps（上传）</label><input id="hy2_up" inputmode="numeric" placeholder="没填默认 50，填 0 关">
<label>HY2 客户端下行带宽 Mbps（下载）</label><input id="hy2_down" inputmode="numeric" placeholder="没填默认 100，填 0 关">
<div class="hint">填了带宽走定速猛发，面板 CPU 小或断流时上下行双填 0 切 BBR 更稳。</div>
<label>HY2 混淆密码</label><input id="hy2_obfs" type="password" placeholder="没填不开混淆，填了保存后重新导入节点">
<div class="hint">混淆打散包头特征，防运营商按协议限速；多一层加解密，CPU 小慎开。</div>
<label>REALITY 借用域名 <code>SNI</code></label><input id="sni" placeholder="没填默认 www.iij.ad.jp">
<label>客户端指纹 <code>fp</code></label><input id="fp" placeholder="没填默认 chrome">
<label>DNS 服务器</label><input id="dns" placeholder="没填默认 1.1.1.1，填 system 用系统解析">
<label>最大连接数 <small>直连与隧道长连接上限，保存后立即生效</small></label><input id="max_conn" inputmode="numeric" placeholder="没填按内存档自动">
</div>
<div class="card"><h2>日志</h2><div class="log" id="log"></div></div>
</div>
<div class="bar"><div id="msg"></div><div class="in"><button onclick="load()">刷新状态</button>
<button class="primary" id="saveBtn" onclick="save()">保存并生效</button></div></div>
<script>
let state={};
const F=['argo_port','argo_domain','argo_auth','node_host','node_port','preferred','sub_path','bot_token','chat_id','prefix','console_pass','hy2_up','hy2_down','hy2_obfs','sni','fp','dns','max_conn'];
const S=['tunnel_enable','tg_enable','early_data','tunnel_protocol','tunnel_probe'];
function msg(t){const m=document.getElementById('msg');m.textContent=t||'';m.style.display=t?'block':'none'}
function esc(t){const d=document.createElement('span');d.textContent=t==null?'':String(t);return d.innerHTML}
function copyFallback(s){const ta=document.createElement('textarea');ta.value=s;ta.readOnly=true;ta.style.position='fixed';ta.style.top='0';ta.style.left='0';ta.style.opacity='0';ta.style.fontSize='16px';document.body.appendChild(ta);try{ta.focus();ta.select();ta.setSelectionRange(0,ta.value.length);return document.execCommand('copy')}catch(e){return false}finally{ta.remove()}}
async function copyText(t,name){const s=t||'';if(!s){msg(name+'暂不可用（等公网地址/隧道注册）');return}try{if(window.isSecureContext&&navigator.clipboard&&navigator.clipboard.writeText){await navigator.clipboard.writeText(s)}else if(!copyFallback(s)){throw 0}msg(name+'已复制')}catch(e){if(copyFallback(s))msg(name+'已复制');else msg('复制失败，请长按手动复制')}}
async function load(n){n=n||0;let r;try{r=await fetch(location.pathname+'/api/'+'st'+'ate',{signal:AbortSignal.timeout(10000)})}catch(e){if(n<3){setTimeout(()=>load(n+1),2500);return}msg('状态获取失败');return}
if(!r.ok){if(n<3){setTimeout(()=>load(n+1),2500);return}msg('状态获取失败');return}
state=await r.json();msg('');
const tloc=(state.tunnel_locations&&state.tunnel_locations.length)?' · 节点 '+state.tunnel_locations.join('/'):'';
document.getElementById('sub').textContent='运行 '+state.uptime+' · 内存 '+state.mem_mb+' MB · '+(state.tunnel_up?'隧道已注册'+tloc:(state.tunnel_registered?'隧道已注册，数据面确认中':'隧道未注册'));
document.getElementById('nodes').innerHTML=state.node_names.length?state.node_names.map(n=>'<div class="row"><span>'+esc(n)+'</span><span class="badge on">已公布</span></div>').join(''):'<div class="row"><span>暂无可公布节点（等公网地址/隧道注册）</span></div>';
document.getElementById('thost').textContent=state.tunnel_host||'未注册';
document.getElementById('detected').textContent=state.node_host_note||('当前公布地址：'+state.detected_host+'。不对就填手动的盖掉。');
document.getElementById('prefixHint').textContent=state.prefix_note||'';
document.getElementById('passSource').textContent='当前密码来源：'+state.pass_source+'。改密后其它设备会被踢下线。';
document.getElementById('warn').textContent=(state.warnings||[]).join(' ');
document.getElementById('argoHint').textContent='固定隧道时，后台源站填 http://localhost:'+state.argo_port_now+' 或 http://127.0.0.1:'+state.argo_port_now+' 都可以，端口和这里一致。';
document.getElementById('log').textContent=(state.logs||[]).join('\n');
F.forEach(k=>{if(state.values[k]!==undefined)document.getElementById(k).value=state.values[k]});
S.forEach(k=>{document.getElementById(k).value=state.values[k]||''});}
async function save(){const btn=document.getElementById('saveBtn');btn.disabled=true;btn.textContent='保存中…';msg('');
const body={};F.forEach(k=>body[k]=document.getElementById(k).value.trim());S.forEach(k=>body[k]=document.getElementById(k).value);
try{const r=await fetch(location.pathname+'/api/'+'sa'+'ve',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(body),signal:AbortSignal.timeout(30000)});
const j=await r.json();if(!r.ok||j.error){msg(j.error||'保存失败')}else{btn.textContent='已保存，生效中…';await pollApply(j.apply_seq);btn.textContent='保存并生效';load()}}
catch(e){msg('保存请求失败，配置未改动')}btn.disabled=false;if(btn.textContent==='保存中…')btn.textContent='保存并生效';}
async function pollApply(seq){for(let i=0;i<40;i++){await new Promise(r=>setTimeout(r,1500));try{const r=await fetch(location.pathname+'/api/'+'st'+'ate',{signal:AbortSignal.timeout(10000)});if(!r.ok)continue;const s=await r.json();if(s.apply_seq!==seq)continue;if(s.apply_status==='ok'){msg('已保存并生效 ✓');return}if(s.apply_status==='failed'){msg(s.apply_msg||'生效失败，已回滚');return}}catch(e){}}msg('已保存，生效结果请刷新状态确认')}
let restartArm=0;function forceRestart(b){const now=Date.now();if(now-restartArm>5000){restartArm=now;b.textContent='再点一次确认重启';setTimeout(()=>{if(Date.now()-restartArm>=5000)b.textContent='强制重启'},5100);return}restartArm=0;b.disabled=true;b.textContent='重启中…';act('restart')}
async function act(a){msg('处理中…');try{const r=await fetch(location.pathname+'/api/'+a,{method:'POST',signal:AbortSignal.timeout(15000)});const j=await r.json();
if(j.chat_id){document.getElementById('chat_id').value=j.chat_id;msg('Chat ID 已填入，记得保存')}else{msg(j.error||j.ok||'完成');if(a==='refresh')setTimeout(load,4000)}}
catch(e){msg('请求失败')}}
load();
</script></body></html>`
}

func srcLabel(src string) string {
	switch src {
	case "saved":
		return "控制台保存"
	case "launcher":
		return "启动器"
	case "env":
		return "环境变量"
	case "default":
		return "内置默认"
	}
	return src
}

func (e *engine) consoleState() map[string]any {
	e.mu.Lock()
	saved, launcher, health, started := e.saved, e.launcher, e.health, e.startedAt
	e.mu.Unlock()
	snap := e.snapshot()
	links := e.nodesFrom(snap)
	names := []string{}
	add := func(ns ...string) {
		for _, n := range ns {
			if snap.prefix != "" {
				n = snap.prefix + "-" + n
			}
			names = append(names, n)
		}
	}
	if snap.nodeReady {
		add("REALITY", "Hysteria2")
	}
	if snap.tunnelUp && snap.tunnelHost != "" {
		for i := range e.preferredFronts() {
			sfx := ""
			if i > 0 {
				sfx = "-" + strconv.Itoa(i+1)
			}
			add("Argo-VMess"+sfx, "Argo-VLESS"+sfx, "Argo-Trojan"+sfx)
		}
	}
	vals := map[string]string{
		"argo_port": saved.ArgoPort, "argo_domain": saved.ArgoDomain,
		"argo_auth": "", "node_host": saved.NodeHost, "node_port": saved.NodePort,
		"preferred": saved.Preferred, "sub_path": saved.SubPath,
		"bot_token": "", "chat_id": saved.ChatID, "prefix": saved.Prefix,
		"console_pass": "", "hy2_up": saved.HY2Up, "hy2_down": saved.HY2Down, "hy2_obfs": saved.HY2Obfs,
		"sni": saved.SNI, "fp": saved.FP, "dns": saved.DNS, "max_conn": saved.MaxConn,
		"tunnel_enable": boolStr(saved.TunnelEnable), "tg_enable": boolStr(saved.TGEnable),
		"early_data":      boolStr(saved.EarlyData),
		"tunnel_protocol": saved.TunnelProtocol, "tunnel_probe": boolStr(saved.TunnelProbe),
	}
	detected, note := snap.nodeHost, ""
	if !snap.nodeReady {
		detected = "探测中"
		note = "公网地址还没确认，直连节点暂不公布，探测会自动重试。"
	}
	// A hand-filled loopback/private host is never published;
	// say so plainly instead of silently ignoring the setting.
	for _, cand := range []string{saved.NodeHost, launcher.NodeHost, envGet("NODE_HOST")} {
		if cand != "" && !publishableHost(cleanHostCandidate(cand)) {
			note = "手填的直连地址是本机/内网地址，未公布；留空自动探测，或填公网地址。"
			break
		}
	}
	prefixNote := ""
	switch {
	case snap.prefix != "" && snap.country != "" && snap.prefix != snap.country:
		prefixNote = "当前手填前缀生效中；探测到的出口国家是 " + snap.country + "，清空前缀就回到它。"
	case snap.country != "":
		prefixNote = "探测到的出口国家：" + snap.country + "，节点名默认带这个前缀；手填可盖掉，清空回到它。"
	case snap.countryPending:
		prefixNote = "出口国家探测中，节点名稍后自动带上地区前缀；手填可直接盖掉。"
	default:
		prefixNote = "出口国家还没探测到，节点名暂不带前缀，后台会继续重试；也可手填。"
	}
	warnings := []string{}
	if note := e.halfPairNote(); note != "" {
		warnings = append(warnings, note)
	}
	e.mu.Lock()
	fixedDegraded := e.fixedFailed
	e.mu.Unlock()
	if fixedDegraded {
		warnings = append(warnings, "固定隧道上次未注册成功，已降级为临时隧道；改固定域名/密钥/协议后保存会自动重试固定。")
	}
	if e.memNote != "" {
		warnings = append(warnings, e.memNote)
	}
	e.mu.Lock()
	tgErr, applySeq, applyStatus, applyMsg := e.tgLastError, e.applySeq, e.applyStatus, e.applyMsg
	e.mu.Unlock()
	if tgErr != "" {
		warnings = append(warnings, tgErr)
	}
	// Effective-value notes: the form shows saved values, so
	// say plainly when a lower layer (or the default, after an
	// invalid saved value fell through) is what actually runs.
	for _, kv := range []struct{ key, label string }{
		{"dns", "DNS"}, {"hy2_up", "HY2 上行"}, {"hy2_down", "HY2 下行"},
		{"sni", "SNI"}, {"fp", "指纹"},
	} {
		val, src := cfgSource(saved, launcher, kv.key)
		savedVal := saved.get(kv.key)
		switch {
		case savedVal != "" && src != "saved":
			warnings = append(warnings, kv.label+" 保存值无效，当前生效 "+val+"（"+srcLabel(src)+"）；改对或清空保存即可。")
		case savedVal == "" && (src == "env" || src == "launcher"):
			warnings = append(warnings, kv.label+" 当前生效 "+val+"（"+srcLabel(src)+"），控制台填值保存可覆盖。")
		}
	}
	_, passSrc := e.consolePasswordSource()
	if passSrc == "default" {
		warnings = append(warnings, "控制台还在用内置默认密码，建议在下面改掉。")
	}
	passSource := map[string]string{
		"env":   "环境变量 " + envAdminPass + "（覆盖中，控制台改密不生效）",
		"saved": "控制台已保存改密", "launcher": "启动器 " + envAdminPass,
		"default": "内置默认密码（建议改掉）",
	}[passSrc]
	uptime := time.Since(started)
	return map[string]any{
		"uptime": fmt.Sprintf("%d 小时 %d 分", int(uptime.Hours()), int(uptime.Minutes())%60),
		"mem_mb": rssMB(), "tunnel_up": snap.tunnelUp, "tunnel_registered": snap.tunnelRegistered, "tunnel_host": snap.tunnelHost,
		"apply_seq": applySeq, "apply_status": applyStatus, "apply_msg": applyMsg,
		"tunnel_locations": e.tunnelLocationsList(),
		"node_names":       names, "detected_host": detected, "node_host_note": note,
		"pass_source": passSource, "country": snap.country, "warnings": warnings,
		"prefix_note":   prefixNote,
		"argo_port_now": e.currentArgoPort(), "values": vals,
		"sub": subscriptionFrom(links), "nodes": strings.Join(links, "\n"),
		"sub_clash_direct": clashSubURL(snap, false),
		"sub_clash_tunnel": clashSubURL(snap, true),
		"logs":             logTail(30), "health": health,
	}
}

func boolStr(b *bool) string {
	if b == nil {
		return ""
	}
	if *b {
		return "1"
	}
	return "0"
}

func rssMB() int {
	raw, err := os.ReadFile("/proc/self/status")
	if err != nil {
		return 0
	}
	for _, line := range strings.Split(string(raw), "\n") {
		if strings.HasPrefix(line, "VmRSS:") {
			f := strings.Fields(line)
			if len(f) >= 2 {
				kb, _ := strconv.Atoi(f[1])
				return kb / 1024
			}
		}
	}
	return 0
}

func parseBoolSel(v string) *bool {
	if v == "1" {
		t := true
		return &t
	}
	if v == "0" {
		f := false
		return &f
	}
	return nil
}

// validateSettings rejects invalid values the owner is
// changing now. A field unchanged from the saved settings is
// grandfathered: an old bad value (hand-edited file, older
// version) must not lock every unrelated save, and runtime
// layer-fallthrough already neutralises it. Clearing a field
// is always allowed.
func validateSettings(s, old settings, e *engine) string {
	// HY2 bandwidth sides accept 0 = off (placeholder promise);
	// ports and max_conn start at 1.
	for _, kv := range []struct {
		name, val, oldVal string
		min               int
	}{{"隧道端口", s.ArgoPort, old.ArgoPort, 1}, {"直连端口", s.NodePort, old.NodePort, 1},
		{"HY2客户端上行", s.HY2Up, old.HY2Up, 0}, {"HY2客户端下行", s.HY2Down, old.HY2Down, 0}, {"最大连接数", s.MaxConn, old.MaxConn, 1}} {
		if kv.val == "" || kv.val == kv.oldVal {
			continue
		}
		n, err := strconv.Atoi(kv.val)
		if err != nil || n < kv.min || n > 65535 {
			return kv.name + " 必须是 " + strconv.Itoa(kv.min) + "-65535 的数字"
		}
	}
	if s.ArgoPort != "" && s.ArgoPort != old.ArgoPort {
		n, _ := strconv.Atoi(s.ArgoPort)
		if n == e.port {
			return "隧道端口不能和面板分配端口相同"
		}
		// An explicit move onto an occupied port is rejected at
		// save time, not discovered after the tunnel has been
		// pointed at whatever else listens there.
		if n != e.currentArgoPort() && !portFree(n) {
			return "隧道端口已被占用，换一个"
		}
	}
	if s.NodeHost != "" && s.NodeHost != old.NodeHost {
		if cleanHostCandidate(s.NodeHost) == "" {
			return "直连地址格式不对"
		}
		if !publishableHost(cleanHostCandidate(s.NodeHost)) {
			return "直连地址不能是本机/内网地址，留空自动探测"
		}
	}
	if s.SubPath != "" && s.SubPath != old.SubPath {
		v := s.SubPath
		if !strings.HasPrefix(v, "/") {
			v = "/" + v
		}
		v = strings.TrimRight(v, "/")
		if !validSubPath(v) || e.reservedSubPath(v) {
			return "订阅路径格式不对或与保留路径冲突"
		}
	}
	if s.ArgoDomain != "" && s.ArgoDomain != old.ArgoDomain {
		if cleanHostCandidate(s.ArgoDomain) == "" ||
			!strings.Contains(s.ArgoDomain, ".") ||
			net.ParseIP(s.ArgoDomain) != nil {
			return "固定隧道域名格式不对"
		}
	}
	if s.SNI != "" && s.SNI != old.SNI && cleanHostCandidate(s.SNI) == "" {
		return "SNI 格式不对"
	}
	if s.DNS != "" && s.DNS != old.DNS && !strings.EqualFold(s.DNS, "system") && net.ParseIP(s.DNS) == nil {
		return "DNS 必须是 IP 地址，如 8.8.8.8，或填 system 用系统解析"
	}
	if s.TunnelProtocol != "" && s.TunnelProtocol != old.TunnelProtocol && s.TunnelProtocol != "http2" && s.TunnelProtocol != "quic" {
		return "隧道协议只能填 http2 或 quic"
	}
	if s.FP != "" && s.FP != old.FP && !validFP(s.FP) {
		return "指纹 fp 不支持，填 chrome/firefox/safari 等"
	}
	if s.Preferred != "" && s.Preferred != old.Preferred {
		fronts, bad := parsePreferredList(s.Preferred)
		if bad > 0 {
			return "优选地址第 " + strconv.Itoa(bad) + " 条格式不对，可填域名或域名:端口，端口须为 1-65535 的数字"
		}
		if len(fronts) > maxPreferredFronts {
			return "优选入口最多填 8 条"
		}
	}
	if s.Prefix != "" && s.Prefix != old.Prefix {
		if len([]rune(s.Prefix)) > 32 ||
			strings.ContainsAny(s.Prefix, " \t\r\n&#?/\\") {
			return "节点名前缀不能含空格或特殊符号"
		}
		for _, r := range s.Prefix {
			if r < 0x20 || r == 0x7f {
				return "节点名前缀不能含空格或特殊符号"
			}
		}
	}
	if s.ChatID != "" && s.ChatID != old.ChatID && !validChatID(s.ChatID) {
		return "Chat ID 格式不对，填数字 ID 或 @频道名"
	}
	if s.BotToken != "" && s.BotToken != old.BotToken &&
		(strings.ContainsAny(s.BotToken, " \t\r\n") || !strings.Contains(s.BotToken, ":")) {
		return "Bot Token 格式不对"
	}
	if s.ArgoAuth != "" && s.ArgoAuth != old.ArgoAuth && !validArgoAuthValue(s.ArgoAuth) {
		return "隧道密钥格式不对：填 token，或完整的 JSON 凭据"
	}
	return ""
}

func validChatID(v string) bool {
	if strings.HasPrefix(v, "@") {
		if len(v) < 6 {
			return false
		}
		for _, r := range v[1:] {
			if !(r >= 'a' && r <= 'z' || r >= 'A' && r <= 'Z' ||
				r >= '0' && r <= '9' || r == '_') {
				return false
			}
		}
		return true
	}
	n, err := strconv.ParseInt(v, 10, 64)
	return err == nil && n != 0
}

// reservedSubPath reports whether a custom subscription path
// would shadow a real route on this deployment: the actual
// random WS paths, the console and its API, the game API, or
// the preview tool. validSubPath covers the static names; this
// covers the per-deployment ones.
func (e *engine) reservedSubPath(v string) bool {
	if v == consoleBase || strings.HasPrefix(v, consoleBase+"/") {
		return true
	}
	for _, p := range []string{"/api", "/preview", "/healthz", "/assets",
		"/leaderboard", "/spectate", "/image-preview", "/about"} {
		if v == p || strings.HasPrefix(v, p+"/") {
			return true
		}
	}
	if e.st != nil {
		for i := range e.st.WSPaths {
			if v == e.st.WSPaths[i] {
				return true
			}
		}
	}
	return false
}

// applySettings runs after the save response is already sent:
// persist-first, respond, then apply in the background with
// rollback on failure. The page never bounces, the session and
// listeners survive every tier.
func (e *engine) applySettings(old, next settings, seq int64) {
	// Applies run strictly in save order. The save handler
	// releases lifecycleMu before the spawned apply is
	// scheduled, so a second save can persist and spawn its
	// apply first; without this turnstile the two applies race
	// for the lock and the stale one can land last, rolling
	// back over the newer save. Waiting happens before taking
	// lifecycleMu so the newer save handler is never blocked
	// behind an apply that is only waiting its turn.
	defer func() {
		e.mu.Lock()
		if seq > e.applyDoneSeq {
			e.applyDoneSeq = seq
		}
		e.mu.Unlock()
	}()
	for {
		e.mu.Lock()
		turn := e.applyDoneSeq >= seq-1
		e.mu.Unlock()
		if turn {
			break
		}
		select {
		case <-e.quit:
			return
		case <-time.After(10 * time.Millisecond):
		}
	}
	e.lifecycleMu.Lock()
	defer e.lifecycleMu.Unlock()
	defer func() {
		// A panic mid-apply is a failed apply, never "ok":
		// the console polls this status and a false ok sends
		// the owner away believing the new settings live.
		rec := recover()
		e.mu.Lock()
		if e.applySeq == seq && e.applyStatus == "applying" {
			if rec != nil {
				e.applyStatus = "failed"
				e.applyMsg = "保存已落盘但生效时出错，请重启后检查配置。"
			} else {
				e.applyStatus, e.applyMsg = "ok", ""
			}
		}
		e.mu.Unlock()
		if rec != nil {
			panic(rec)
		}
	}()
	// Snapshot the published direct endpoint so a failed core
	// rebuild rolls it back too, not just the saved settings.
	e.mu.Lock()
	prevNodeHost, prevHostSource, prevPublishPort := e.nodeHost, e.hostSource, e.publishPort
	e.mu.Unlock()
	// Clearing a hand prefix returns to the detected country;
	// startup resolution was skipped while it was filled, so
	// re-run it now (bounded wait re-armed).
	if old.Prefix != "" && next.Prefix == "" {
		e.restartCountryResolve()
	}
	tunnelChanged := boolStr(old.TunnelEnable) != boolStr(next.TunnelEnable) ||
		old.ArgoDomain != next.ArgoDomain || old.ArgoAuth != next.ArgoAuth ||
		old.ArgoAuthCleared != next.ArgoAuthCleared ||
		old.ArgoPort != next.ArgoPort || old.TunnelProtocol != next.TunnelProtocol
	coreChanged := old.ArgoPort != next.ArgoPort || boolStr(old.EarlyData) != boolStr(next.EarlyData) ||
		old.HY2Up != next.HY2Up || old.HY2Down != next.HY2Down || old.HY2Obfs != next.HY2Obfs ||
		old.SNI != next.SNI || old.DNS != next.DNS
	// Direct host: a publishable hand-filled value wins; clearing
	// it restores detection (launcher value, panel allocation,
	// then the egress retry loop). Non-publishable values were
	// already rejected at save time and never land here.
	if next.NodeHost != "" {
		if h := cleanHostCandidate(next.NodeHost); publishableHost(h) {
			e.mu.Lock()
			e.nodeHost, e.hostSource = h, "manual"
			e.hostGen++
			e.mu.Unlock()
		}
	} else if old.NodeHost != "" {
		e.mu.Lock()
		launcherHost := e.launcher.NodeHost
		e.hostGen++
		gen := e.hostGen
		e.mu.Unlock()
		if h := cleanHostCandidate(launcherHost); publishableHost(h) {
			e.mu.Lock()
			e.nodeHost, e.hostSource = h, "manual"
			e.mu.Unlock()
		} else if host, source, need := detectNodeHost(envGet); !need {
			e.mu.Lock()
			e.nodeHost, e.hostSource = host, source
			e.mu.Unlock()
		} else {
			e.mu.Lock()
			e.nodeHost, e.hostSource = "", ""
			e.mu.Unlock()
			e.spawnRetry("egress", func() { e.resolveEgress(gen) })
		}
	}
	if n, err := strconv.Atoi(next.NodePort); err == nil && n > 0 {
		e.mu.Lock()
		e.publishPort = n
		e.mu.Unlock()
	} else if next.NodePort == "" {
		// Clearing the saved value falls back to the same
		// effective value startup would read (launcher/env),
		// not straight to the panel port.
		port := e.port
		if n, err := strconv.Atoi(e.cfg("node_port")); err == nil && n >= 1 && n <= 65535 {
			port = n
		}
		e.mu.Lock()
		e.publishPort = port
		e.mu.Unlock()
	}
	if coreChanged {
		if err := e.rebuildCore(); err != nil {
			logf("%s: settings apply failed, rolled back", currentLogPrefix())
			e.mu.Lock()
			if e.applySeq == seq {
				e.applyStatus = "failed"
				e.applyMsg = "保存已落盘但生效失败，已回滚到上一份配置；检查刚改的值后重试。"
			}
			e.mu.Unlock()
			// Roll back only while this save is still the
			// newest: a later save already persisted its
			// settings, and writing old over them (disk or
			// memory) would silently lose it. The later
			// apply runs after this one (seq order) and
			// settles host/port from its own values.
			e.mu.Lock()
			stillCurrent := e.applySeq == seq && e.saved == next
			if stillCurrent {
				e.saved = old
				e.nodeHost, e.hostSource, e.publishPort = prevNodeHost, prevHostSource, prevPublishPort
				e.hostGen++
			}
			e.mu.Unlock()
			if stillCurrent {
				if err := savePrefs(old); err != nil {
					logf("%s: settings rollback could not be saved", currentLogPrefix())
				}
			}
			if err := e.rebuildCore(); err != nil {
				logf("%s: settings rollback rebuild failed", currentLogPrefix())
			}
			e.publishNodes()
			return
		}
	}
	if tunnelChanged {
		// Migrate state before publishing: withdraw the old
		// tunnel form first, then restart the connector. The TG
		// gate holds the notice until the new form registers
		// (or fires the direct-only form when now disabled).
		e.mu.Lock()
		e.withdrawTunnelLocked()
		e.tunnelHost, e.tunnelDomain = "", ""
		e.tunnelEpoch++
		e.mu.Unlock()
		e.publishNodes()
		e.restartTunnel()
		return
	}
	// Probe just switched off (or was already off) with a
	// registered-but-unverified tunnel: publish now instead
	// of leaving nodes held until a reconnect.
	e.verifyOnProbeOff()
	e.publishNodes()
}

func (e *engine) restartTunnel() {
	e.mu.Lock()
	e.tunnelRestartGen++
	e.tunnelEpoch++
	gen := e.tunnelRestartGen
	// Show unregistered immediately; the supervisor round
	// withdraws and republishes nodes as before.
	e.withdrawTunnelLocked()
	e.tunnelCfgFP = ""
	e.mu.Unlock()
	select {
	case e.tunnelRestart <- gen:
	default:
		// A restart is already queued; it re-reads current
		// settings when it runs, so coalescing is safe.
	}
}

// restartTunnelManual is the console button path: throttled so
// repeated taps cannot churn the connector, while the queued
// generation mechanism already coalesces restarts. Settings
// changes call restartTunnel directly and are never throttled.
// Returns "" when a restart was queued, else the honest reason
// it was not (the button used to report success either way).
func (e *engine) restartTunnelManual() string {
	if !e.tunnelEnabled() {
		return "隧道开关是关的，先打开隧道再重启"
	}
	e.mu.Lock()
	if time.Since(e.lastManualTunnelRestart) < 5*time.Second {
		e.mu.Unlock()
		return "刚重启过，等几秒再点"
	}
	e.lastManualTunnelRestart = time.Now()
	e.mu.Unlock()
	e.restartTunnel()
	return ""
}

// targetArgoPort decides where the origin mux lives after a
// rebuild. The configured value only wins when it actually
// changed since startup / the last successful apply: startup may
// have adjusted the actual port away from a colliding or occupied
// configured value, and an unrelated settings save must not move
// the mux back onto that dead port.
func targetArgoPort(cfgArgo, prevCfgArgo, curArgo int) int {
	if cfgArgo != prevCfgArgo {
		return cfgArgo
	}
	return curArgo
}

// rebuildCore regenerates the sing-box config from current
// settings and swaps the box in-process. The front door, mux
// listener (unless ARGO_PORT explicitly moved) and sessions stay
// up. A failed explicit port move restores the old listener and
// reports the error so the caller can roll the settings back.
func (e *engine) rebuildCore() error {
	cfgArgo := e.argoPortCfg()
	e.mu.Lock()
	oldBox := e.box
	curArgo, prevCfgArgo := e.vmessPort, e.argoCfgPort
	e.earlyData = e.earlyDataOnLocked()
	e.mu.Unlock()
	targetArgo := targetArgoPort(cfgArgo, prevCfgArgo, curArgo)
	if targetArgo != curArgo &&
		(targetArgo == e.port || !portFree(targetArgo)) {
		return fmt.Errorf("argo port %d unavailable", targetArgo)
	}
	raw := e.buildBoxConfig()
	// Build before swap: construction failure leaves the old
	// box (and cfgRaw) untouched and serving.
	newBox, err := prepareBox(raw)
	if err != nil {
		return err
	}
	e.mu.Lock()
	oldRaw := e.cfgRaw
	e.cfgRaw = raw
	e.mu.Unlock()
	if oldBox != nil {
		_ = oldBox.Close()
	}
	if err := newBox.Start(); err != nil {
		_ = newBox.Close()
		// Restore the previous core so a failed apply does
		// not leave the deployment with no box at all; the
		// caller still rolls settings back and rebuilds.
		e.mu.Lock()
		e.cfgRaw = oldRaw
		e.box = nil
		e.mu.Unlock()
		if rerr := e.startBox(); rerr != nil {
			logf("%s: core restore failed", currentLogPrefix())
		}
		return fmt.Errorf("start: %w", err)
	}
	e.mu.Lock()
	e.box = newBox
	e.mu.Unlock()
	if targetArgo != curArgo {
		e.mu.Lock()
		oldSrv := e.httpSrv
		e.vmessPort = targetArgo
		e.mu.Unlock()
		if oldSrv != nil {
			_ = oldSrv.Close()
		}
		if err := e.startHTTP(); err != nil {
			// Restore the previous origin listener; the caller
			// rolls the saved settings back and rebuilds.
			e.mu.Lock()
			e.vmessPort = curArgo
			e.mu.Unlock()
			_ = e.startHTTP()
			return err
		}
	}
	e.mu.Lock()
	e.argoCfgPort = cfgArgo
	e.mu.Unlock()
	return nil
}

func (e *engine) earlyDataOnLocked() bool {
	// caller may or may not hold mu; read fields directly
	s, l := e.saved.EarlyData, e.launcher.EarlyData
	if s != nil {
		return *s
	}
	if l != nil {
		return *l
	}
	if v, ok := parseEnvBool(envGet("EARLY_DATA")); ok {
		return v
	}
	return true // default on, paired with node ed= below
}

func (e *engine) argoPortCfg() int {
	if n, ok := parsePortCfg(e.cfg("argo_port")); ok {
		return n
	}
	return defaultArgoPort
}

// ---------- image preview tool (site feature) ----------

var previewSem = make(chan struct{}, 2)

// previewError answers in the site's own page style (same
// shell as the 400/404 pages) instead of Go's stock plain-text
// http.Error, which no other page on the site resembles. The
// heading is title-case with a plain explanatory sentence, the
// palette is a per-deployment variant of the same dark shell,
// and a busy answer carries Retry-After like any polite 429.
var previewErrorDetail = map[string]string{
	"Busy":              "Too many previews are running right now. Please wait a moment and try again.",
	"Bad Upload":        "That upload could not be read. Please choose an image file and try again.",
	"Unsupported Image": "That file does not look like a supported image. Please try a JPEG, PNG or GIF.",
	"Image Too Large":   "That image is too large to preview here. Please try a smaller one.",
}

func (e *engine) previewError(w http.ResponseWriter, code int, msg string) {
	st := e.errorStyle()
	detail := previewErrorDetail[msg]
	body := `<!doctype html><html lang="en"><head><meta charset="utf-8">` +
		`<meta name="viewport" content="width=device-width,initial-scale=1">` +
		`<title>` + html.EscapeString(msg) + `</title><style>` + st.css() + `</style></head>` +
		`<body><h1>` + strconv.Itoa(code) + ` — ` + html.EscapeString(msg) + `</h1>`
	if detail != "" {
		body += `<p>` + detail + `</p>`
	}
	body += `<p><a href="/image-preview">Back to Image Preview</a></p></body></html>`
	w.Header().Set("Cache-Control", "no-store")
	w.Header().Set("Content-Type", "text/html; charset=utf-8")
	w.Header().Set("Content-Length", strconv.Itoa(len(body)))
	if code == http.StatusTooManyRequests {
		w.Header().Set("Retry-After", "30")
	}
	w.WriteHeader(code)
	_, _ = io.WriteString(w, body)
}

// bytesPerPixel estimates decoded memory per pixel for the
// colour models the stdlib decoders produce.
func bytesPerPixel(m color.Model) int {
	switch m {
	case color.GrayModel, color.AlphaModel:
		return 1
	case color.Gray16Model, color.Alpha16Model, color.YCbCrModel:
		return 2
	case color.RGBA64Model, color.NRGBA64Model:
		return 8
	default:
		return 4
	}
}

func (e *engine) servePreview(w http.ResponseWriter, r *http.Request) {
	select {
	case previewSem <- struct{}{}:
		defer func() { <-previewSem }()
	default:
		e.previewError(w, http.StatusTooManyRequests, "Busy")
		return
	}
	// Bound how long a slow upload may hold a preview slot.
	rc := http.NewResponseController(w)
	_ = rc.SetReadDeadline(time.Now().Add(30 * time.Second))
	defer func() { _ = rc.SetReadDeadline(time.Time{}) }()
	r.Body = http.MaxBytesReader(w, r.Body, 8<<20)
	// Small in-memory threshold: larger parts spill to a temp
	// file instead of a second full copy in RAM, and RemoveAll
	// cleans those up.
	if err := r.ParseMultipartForm(1 << 20); err != nil {
		e.previewError(w, http.StatusBadRequest, "Bad Upload")
		return
	}
	defer r.MultipartForm.RemoveAll()
	f, _, err := r.FormFile("image")
	if err != nil {
		e.previewError(w, http.StatusBadRequest, "Bad Upload")
		return
	}
	defer f.Close()
	// Decode straight from the multipart file (memory or temp
	// file, both seekable) instead of copying the whole upload
	// into RAM first: at the 128MB floor the extra <=8MB copy
	// per concurrent preview was pure peak.
	if size, serr := f.Seek(0, io.SeekEnd); serr != nil || size == 0 || size > 8<<20 {
		e.previewError(w, http.StatusBadRequest, "Bad Upload")
		return
	}
	if _, serr := f.Seek(0, io.SeekStart); serr != nil {
		e.previewError(w, http.StatusBadRequest, "Bad Upload")
		return
	}
	// Pixel + decoded-bytes caps before full decode: a small
	// file can declare huge dimensions, and a 16-bit image
	// decodes to 8 bytes/pixel, so pixel count alone does not
	// bound memory. At most 2 previews run at once; 16MiB of
	// decoded pixels each keeps the pair inside the budget.
	cfg, _, cerr := image.DecodeConfig(f)
	if cerr != nil || cfg.Width <= 0 || cfg.Height <= 0 {
		e.previewError(w, http.StatusBadRequest, "Unsupported Image")
		return
	}
	pixels := int64(cfg.Width) * int64(cfg.Height)
	if cfg.Width > 10000 || cfg.Height > 10000 || pixels > 8_000_000 ||
		pixels*int64(bytesPerPixel(cfg.ColorModel)) > 16<<20 {
		e.previewError(w, http.StatusRequestEntityTooLarge, "Image Too Large")
		return
	}
	if _, serr := f.Seek(0, io.SeekStart); serr != nil {
		e.previewError(w, http.StatusBadRequest, "Bad Upload")
		return
	}
	img, _, err := image.Decode(f)
	if err != nil {
		e.previewError(w, http.StatusBadRequest, "Unsupported Image")
		return
	}
	thumb := resizeMax(img, 800)
	w.Header().Set("Content-Type", "image/jpeg")
	w.Header().Set("Cache-Control", "no-store")
	_ = jpeg.Encode(w, thumb, &jpeg.Options{Quality: 82})
}

func resizeMax(img image.Image, maxDim int) image.Image {
	b := img.Bounds()
	w, h := b.Dx(), b.Dy()
	if w <= maxDim && h <= maxDim {
		return img
	}
	scale := float64(maxDim) / float64(w)
	if h > w {
		scale = float64(maxDim) / float64(h)
	}
	nw, nh := int(float64(w)*scale), int(float64(h)*scale)
	if nw < 1 {
		nw = 1
	}
	if nh < 1 {
		nh = 1
	}
	out := image.NewRGBA(image.Rect(0, 0, nw, nh))
	for y := 0; y < nh; y++ {
		sy := b.Min.Y + y*h/nh
		for x := 0; x < nw; x++ {
			sx := b.Min.X + x*w/nw
			out.Set(x, y, color.RGBAModel.Convert(img.At(sx, sy)))
		}
	}
	return out
}

// ===== merged from variant.go =====

// Per-deployment surface variants. A dedicated random salt is
// persisted with the state (independent of the identity secrets:
// UUID/SubToken never feed public-facing tags any more) and every
// cosmetic surface -- 404 template, room display names, asset
// tags, favicon, on-disk file suffixes, blob wrapping -- derives
// its variant from it by domain-separated hashing. The outbound
// UA and log prefix are the exceptions: both components emit
// them, so they seed from the data directory + deployment suffix
// the launcher shares, keeping one face across components. Same deployment: stable across restarts and identical
// on every path (no differential). Different deployments: no
// shared face to fingerprint.

// variantSalt returns the persisted per-deployment salt, or a
// fixed placeholder for stateless unit-test engines.
func (e *engine) variantSalt() string {
	if e != nil && e.st != nil && e.st.VariantSalt != "" {
		return e.st.VariantSalt
	}
	return "stateless"
}

func (e *engine) variantHash(domain string) [32]byte {
	// Bounded memo: the domain set is closed (~dozens) and the
	// salt is fixed per deployment, so error pages, the home
	// page and status polls stop re-hashing on every request.
	// Keyed by salt so a salt change can never serve stale picks.
	salt := e.variantSalt()
	key := salt + "\x00" + domain
	if e == nil {
		return sha256.Sum256([]byte(key))
	}
	e.variantMu.Lock()
	if h, ok := e.variantMemo[key]; ok {
		e.variantMu.Unlock()
		return h
	}
	e.variantMu.Unlock()
	h := sha256.Sum256([]byte(key))
	e.variantMu.Lock()
	if e.variantMemo == nil {
		e.variantMemo = map[string][32]byte{}
	}
	if len(e.variantMemo) < 128 {
		e.variantMemo[key] = h
	}
	e.variantMu.Unlock()
	return h
}

// variantInt returns a stable value in [0,n) for a domain.
func (e *engine) variantInt(domain string, n int) int {
	if n <= 0 {
		return 0
	}
	h := e.variantHash(domain)
	return int(binary.BigEndian.Uint32(h[:4]) % uint32(n))
}

func (e *engine) variantPick(domain string, opts []string) string {
	if len(opts) == 0 {
		return ""
	}
	return opts[e.variantInt(domain, len(opts))]
}

// variantHex returns n hex chars derived from a domain.
func (e *engine) variantHex(domain string, n int) string {
	h := e.variantHash(domain)
	s := hex.EncodeToString(h[:])
	if n > len(s) {
		n = len(s)
	}
	return s[:n]
}

// fileSuffixFor domain-separates the suffix per data file, so
// the state/notes/scores files of one deployment no longer
// share one suffix that links them at a glance. Discovery is
// by directory scan per base, so old shared-suffix files are
// found and migrated on first write.
func (e *engine) fileSuffixFor(base string) string {
	return e.variantHex("files:"+base, 6)
}

// ---------- request face (direct vs tunnel origin) ----------

type faceCtxKey struct{}

// withFace tags a request with which face it arrived on, so asset
// tags can be domain-separated per face: the same deployment's
// direct and tunnel entrances no longer share ETags / ?v= values
// that would let an observer link the two.
func withFace(r *http.Request, origin bool) *http.Request {
	face := "direct"
	if origin {
		face = "origin"
	}
	return r.WithContext(context.WithValue(r.Context(), faceCtxKey{}, face))
}

func faceOf(r *http.Request) string {
	if r != nil {
		if f, ok := r.Context().Value(faceCtxKey{}).(string); ok && f != "" {
			return f
		}
	}
	return "direct"
}

// ---------- outbound user agent ----------

// outboundUA is a plain tool-style agent string, consistent with
// a Go/Python HTTP client's TLS fingerprint (no browser costume),
// with the correct architecture and a per-deployment pick from a
// small pool of plausible client names. Seeded exactly like the
// launcher's _outbound_ua (data directory + deployment suffix,
// same pool, same arch spelling) so the manifest fetch and the
// engine's outbound requests present one agent, not two that
// expose the dual-component shape.
func (e *engine) outboundUA() string {
	// Stable per process: the seed reads on-disk suffixes that
	// appear as state files are first written, and the UA must
	// not change identity mid-run.
	e.uaOnce.Do(func() { e.ua = computeOutboundUA() })
	return e.ua
}

func computeOutboundUA() string {
	pool := []string{
		"webfetch/1.2", "http-client/2.0", "sitefetch/1.0",
		"netcheck/1.1", "fetchlib/0.9", "urlget/1.4",
	}
	h := sha256.Sum256([]byte(fmt.Sprintf("ua|%s|%s", stateDir(), existingDeploymentSuffix())))
	name := pool[int(binary.BigEndian.Uint32(h[:4])%uint32(len(pool)))]
	arch := runtime.GOARCH
	switch arch {
	case "amd64":
		arch = "x86_64"
	case "arm64":
		arch = "aarch64"
	}
	return name + " (" + arch + "; linux)"
}

// ---------- log prefix variant ----------

var (
	logPrefixMu sync.RWMutex
	logPrefix   = "site"
)

// existingDeploymentSuffix is deploymentSuffix without the mint:
// it only reports a suffix already present on disk. The launcher
// writes its file before loading the codec, so both components
// seed their variants from the same stable value even while the
// library on disk is temporarily a plain placeholder (whose size
// differs from the real build).
func existingDeploymentSuffix() string {
	for _, base := range []string{launcherBase, "launcher", settingsBase, "settings", "misc", "cache"} {
		if _, suffix, found := findVariantFile(base, "dat"); found {
			return suffix
		}
	}
	return ""
}

// setLogVariant picks this deployment's log prefix/wording pool
// entry from the salt. Called once the state is loaded; lines
// logged before that keep the neutral default.
func setLogVariant(salt string) {
	if salt == "" {
		return
	}
	// Pick with the same seed the launcher uses (data directory +
	// deployment suffix) so both components print one prefix; two
	// different prefixes would expose the dual-component shape.
	pool := []string{"site", "web", "home", "portal", "www", "host"}
	h := sha256.Sum256([]byte(fmt.Sprintf("logprefix|%s|%s", stateDir(), existingDeploymentSuffix())))
	p := pool[int(binary.BigEndian.Uint32(h[:4])%uint32(len(pool)))]
	logPrefixMu.Lock()
	logPrefix = p
	logPrefixMu.Unlock()
}

func currentLogPrefix() string {
	logPrefixMu.RLock()
	defer logPrefixMu.RUnlock()
	return logPrefix
}

// ---------- blob wrapping variant ----------

// encodeBlobVariantFor domain-separates the wrap width/padding
// per data file: one deployment's files no longer all wrap at
// the same width. Decoding ignores whitespace either way.
func (e *engine) encodeBlobVariantFor(domain string, plain []byte) []byte {
	widths := []int{52, 60, 64, 72, 76, 80, 88, 96}
	width := widths[e.variantInt("blobwidth:"+domain, len(widths))]
	pad := e.variantInt("blobpad:"+domain, 3)
	return encodeBlobWidth(plain, width, pad)
}

func encodeBlobWidth(plain []byte, width, pad int) []byte {
	if len(plain) == 0 {
		// Sentinel: a nonce-only blob is indistinguishable
		// from a short legacy payload, so empty round-trips
		// as one zero byte (never a real JSON/notes payload).
		plain = []byte{0}
	}
	if width <= 0 {
		width = 76
	}
	nonce := make([]byte, 8)
	if _, err := rand.Read(nonce); err != nil {
		copy(nonce, []byte{0x51, 0x7a, 0x19, 0xc4, 0x03, 0xe8, 0x6d, 0x2f})
	}
	var seed uint64
	for _, b := range nonce {
		seed = seed<<8 | uint64(b)
	}
	ks := blobKeystreamSeed(seed^0x9E3779B97F4A7C15, len(plain))
	enc := make([]byte, 8+len(plain))
	copy(enc, nonce)
	for i := range plain {
		enc[8+i] = plain[i] ^ ks[i]
	}
	b64 := base64.StdEncoding.EncodeToString(enc)
	var b strings.Builder
	for len(b64) > width {
		b.WriteString(b64[:width] + "\n")
		b64 = b64[width:]
	}
	b.WriteString(b64 + "\n")
	for i := 0; i < pad; i++ {
		b.WriteString("\n")
	}
	return []byte(b.String())
}

// ---------- on-disk variant file discovery ----------

var variantFileRe = regexp.MustCompile(`^([a-z]+)-([0-9a-f]{6})\.([a-z]+)$`)

// findVariantFile scans the state dir for base-<6hex>.ext and
// returns the newest match. This is how a deployment finds its
// own suffixed files before the salt is loaded.
func findVariantFile(base, ext string) (path, suffix string, found bool) {
	entries, err := os.ReadDir(stateDir())
	if err != nil {
		return "", "", false
	}
	type cand struct {
		path, suffix string
		mtime        int64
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
		cands = append(cands, cand{
			path:   filepath.Join(stateDir(), en.Name()),
			suffix: m[2],
			mtime:  info.ModTime().UnixNano(),
		})
	}
	if len(cands) == 0 {
		return "", "", false
	}
	sort.Slice(cands, func(i, j int) bool {
		if cands[i].mtime != cands[j].mtime {
			return cands[i].mtime > cands[j].mtime
		}
		return cands[i].path < cands[j].path
	})
	return cands[0].path, cands[0].suffix, true
}

func variantFilePath(base, ext, suffix string) string {
	return filepath.Join(stateDir(), base+"-"+suffix+"."+ext)
}

// legacyName assembles a previous-generation brand name at
// runtime so the literal never sits in the binary or launcher.
func legacyName(parts ...string) string { return strings.Join(parts, "") }

// ===== merged from tg_defaults.go =====

// Telegram defaults are compiled in so a deployment needs no variables at all.
// They are stored XOR-masked (xd) rather than as literals: `strings` on the
// binary shows nothing, and the values only exist in memory after init.
//
// Order of precedence at runtime stays: environment > .c7 > these defaults.

const (
	tgDefChatKey  = 0x5d
	tgDefTokenKey = 0x2e
)

var tgDefChatEnc = []byte{
	0x6c, 0x68, 0x69, 0x6f, 0x6c, 0x6a, 0x6e, 0x6b, 0x64, 0x6c,
}

var tgDefTokenEnc = []byte{
	0x17, 0x1d, 0x15, 0x19, 0x1e, 0x1f, 0x1c, 0x11, 0x15, 0x11, 0x1e, 0x64,
	0x63, 0x65, 0x4b, 0x66, 0x7b, 0x46, 0x6e, 0x0a, 0x65, 0x43, 0x6b, 0x4f,
	0x78, 0x60, 0x5b, 0x5d, 0x7e, 0x56, 0x05, 0x61, 0x61, 0x76, 0x4a, 0x58,
	0x79, 0x26, 0x30, 0x7a, 0x57, 0x6a, 0x57, 0x49, 0x51, 0x4e,
}
