package main

import (
	"crypto/ecdh"
	"crypto/rand"
	"encoding/base64"
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// ---------- simple 2026121970 stability batch, absorbed ----------

func TestFDLimitTarget(t *testing.T) {
	for _, c := range []struct{ cur, max, want uint64 }{
		{1024, 1048576, 65536},    // capped, not the full hard limit
		{1024, 8192, 8192},        // raise to hard limit under cap
		{4096, 4096, 4096},        // already there
		{131072, 1048576, 131072}, // never lower a higher soft limit
		{1024, 512, 1024},         // degenerate hard<soft: keep cur
	} {
		if got := fdLimitTarget(c.cur, c.max); got != c.want {
			t.Fatalf("fdLimitTarget(%d,%d)=%d want %d", c.cur, c.max, got, c.want)
		}
	}
}

func TestUDPBufferCapTiers(t *testing.T) {
	for limit, want := range map[int]int{
		0: 4 << 20, 128: 4 << 20, 256: 8 << 20, 512: 8 << 20,
		1024: 16 << 20, 8192: 16 << 20,
	} {
		if got := udpBufferCapBytes(limit); got != want {
			t.Fatalf("udpBufferCapBytes(%d)=%d want %d", limit, got, want)
		}
	}
}

func TestRaiseSysctlFloorOnlyRaises(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "rmem_max")
	if err := os.WriteFile(path, []byte("212992\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	raiseSysctlFloor(path, 4<<20)
	if raw, _ := os.ReadFile(path); string(raw) != "4194304" {
		t.Fatalf("not raised: %q", raw)
	}
	raiseSysctlFloor(path, 1<<20) // lower target: no-op
	if raw, _ := os.ReadFile(path); string(raw) != "4194304" {
		t.Fatalf("lowered: %q", raw)
	}
	raiseSysctlFloor(filepath.Join(dir, "missing"), 4<<20) // silent
	if err := os.WriteFile(path, []byte("garbage"), 0o644); err != nil {
		t.Fatal(err)
	}
	raiseSysctlFloor(path, 4<<20) // unparsable: untouched
	if raw, _ := os.ReadFile(path); string(raw) != "garbage" {
		t.Fatalf("garbage overwritten: %q", raw)
	}
}

func testEngine1970(t *testing.T) *engine {
	t.Helper()
	priv, err := ecdh.X25519().GenerateKey(rand.Reader)
	if err != nil {
		t.Fatal(err)
	}
	cert, key, err := selfSigned("www.iij.ad.jp")
	if err != nil {
		t.Fatal(err)
	}
	return &engine{port: 8443, st: &state{
		UUID:        newUUID(),
		PrivateKey:  base64.RawURLEncoding.EncodeToString(priv.Bytes()),
		PublicKey:   base64.RawURLEncoding.EncodeToString(priv.PublicKey().Bytes()),
		ShortID:     randomHex(4),
		CertPEM:     cert,
		KeyPEM:      key,
		VariantSalt: randomHex(16),
	}}
}

func TestBoxConfigMasqueradeAndRealityWindow(t *testing.T) {
	e := testEngine1970(t)
	raw := e.buildBoxConfig()
	var cfg struct {
		Inbounds []map[string]any `json:"inbounds"`
	}
	if err := json.Unmarshal(raw, &cfg); err != nil {
		t.Fatal(err)
	}
	var hy2, reality map[string]any
	for _, in := range cfg.Inbounds {
		switch in["tag"] {
		case "hy2":
			hy2 = in
		case "reality":
			reality = in
		}
	}
	masq, ok := hy2["masquerade"].(map[string]any)
	if !ok {
		t.Fatalf("hy2 masquerade missing: %v", hy2)
	}
	if masq["type"] != "string" || masq["status_code"] != float64(404) {
		t.Fatalf("masquerade not static 404: %v", masq)
	}
	content, _ := masq["content"].(string)
	if content != e.notFoundPage(false) {
		t.Fatal("masquerade content is not the plain public 404")
	}
	// The static page must carry no login door and no route
	// hints; it is served to unauthenticated probes. It must
	// never be the origin mux: no subscription, console or
	// healthz surface may ride the masquerade.
	if strings.Contains(content, "/login") || strings.Contains(content, "healthz") {
		t.Fatal("masquerade content leaks door/healthz")
	}
	tlsCfg, _ := reality["tls"].(map[string]any)
	realityCfg, _ := tlsCfg["reality"].(map[string]any)
	if realityCfg["max_time_difference"] != "5m" {
		t.Fatalf("reality time window: %v", realityCfg)
	}
	// Config must still parse through the real sing-box
	// option layer (masquerade string form + duration).
	// Tagless runs stop at the missing-uTLS gate, which
	// still proves the config parsed (unknown fields fail
	// earlier, as config:).
	if _, err := prepareBox(raw); err != nil &&
		!strings.Contains(err.Error(), "with_utls") {
		t.Fatalf("prepareBox rejects new config: %v", err)
	}
}

// ---------- eooce true-gap absorption, synced from simple 1972 ----------

func TestDerivePublicKeyAndCertGate(t *testing.T) {
	priv, err := ecdh.X25519().GenerateKey(rand.Reader)
	if err != nil {
		t.Fatal(err)
	}
	privB64 := base64.RawURLEncoding.EncodeToString(priv.Bytes())
	want := base64.RawURLEncoding.EncodeToString(priv.PublicKey().Bytes())
	if got, ok := derivePublicKey(privB64); !ok || got != want {
		t.Fatalf("derive = %q %v", got, ok)
	}
	if _, ok := derivePublicKey("broken"); ok {
		t.Fatal("broken private key derived")
	}
	cert, key, err := selfSigned("www.microsoft.com")
	if err != nil {
		t.Fatal(err)
	}
	if !validCertPair(cert, key, "www.microsoft.com") {
		t.Fatal("own cert rejected")
	}
	if validCertPair(cert, key, "other.example.com") {
		t.Fatal("off-SNI cert accepted")
	}
	if certFingerprint(cert) == "" || certFingerprint(key) != "" {
		t.Fatal("fingerprint leaf gate wrong")
	}
}

func TestHostAndArgoAuthGaps(t *testing.T) {
	if got := cleanHostCandidate("HTTPS://Foo.Example.COM:443/x"); got != "foo.example.com" {
		t.Fatalf("clean = %q", got)
	}
	if !isTryCloudflareHost("trycloudflare.com") ||
		isTryCloudflareHost("trycloudflare.com.example.com") {
		t.Fatal("trycloudflare classification wrong")
	}
	bad := `{"AccountTag":" tag","TunnelSecret":"sec","TunnelID":"123e4567-e89b-12d3-a456-426614174000"}`
	if _, _, ok := parseArgoAuth(bad); ok {
		t.Fatal("whitespace credential accepted")
	}
	for _, k := range knownEnvKeys {
		if k == "CFPORT" {
			t.Fatal("ghost CFPORT registered")
		}
	}
	t.Setenv("STATE_DIR", "  /tmp/some-dir  ")
	if got := stateDir(); got != "/tmp/some-dir" {
		t.Fatalf("stateDir = %q", got)
	}
}

func TestSwapDirAtomicLinying(t *testing.T) {
	root := t.TempDir()
	dest := filepath.Join(root, "cache-browser", "chrome")
	if err := os.MkdirAll(dest, 0o755); err != nil {
		t.Fatal(err)
	}
	_ = os.WriteFile(filepath.Join(dest, "chrome"), []byte("old"), 0o755)
	newDir := filepath.Join(root, ".tmp-browser-new-x", "chrome")
	if err := os.MkdirAll(newDir, 0o755); err != nil {
		t.Fatal(err)
	}
	_ = os.WriteFile(filepath.Join(newDir, "chrome"), []byte("new"), 0o755)
	trash := filepath.Join(root, ".tmp-browser-old-x")
	if err := swapDirAtomic(newDir, dest, trash); err != nil {
		t.Fatal(err)
	}
	if raw, _ := os.ReadFile(filepath.Join(dest, "chrome")); string(raw) != "new" {
		t.Fatalf("dest = %q", raw)
	}
	if err := swapDirAtomic(filepath.Join(root, "missing"), dest, trash); err == nil {
		t.Fatal("missing new dir swapped ok")
	}
	if raw, _ := os.ReadFile(filepath.Join(dest, "chrome")); string(raw) != "new" {
		t.Fatalf("old tree not restored: %q", raw)
	}
}

// ---------- lifecycle coordinator / publish gate / quick-only refresh ----------

func TestLifecyclePhaseAndStoppingGate(t *testing.T) {
	e := &engine{quit: make(chan struct{}), st: &state{VariantSalt: "0123456789abcdef"}}
	e.setPhase(phaseStarting)
	if e.getPhase() != phaseStarting || e.stopping() {
		t.Fatal("starting phase wrong")
	}
	e.setPhase(phaseRunning)
	close(e.quit)
	e.setPhase(phaseStopping)
	if !e.stopping() || e.getPhase() != phaseStopping {
		t.Fatal("stopping gate wrong")
	}
	// A stopping engine must not adopt egress or publish.
	if _, ok := e.adoptEgress(0, "203.0.113.9"); ok {
		t.Fatal("stopping engine adopted egress")
	}
	if !e.egressStale(0) {
		t.Fatal("stopping engine egress not stale")
	}
	e.publishNodes() // must be a silent no-op, not a panic/write
	// spawnRetry on a stopping engine returns without running fn.
	ran := false
	e.spawnRetry("test-stop", func() { ran = true })
	e.wg.Wait()
	if ran {
		t.Fatal("spawnRetry ran fn on stopping engine")
	}
}

func TestStartBlockedByStopPending(t *testing.T) {
	gMu.Lock()
	defer gMu.Unlock()
	old := stopPending
	defer func() { stopPending = old }()
	pending := make(chan struct{})
	stopPending = pending
	if !startBlockedByStop() {
		t.Fatal("pending stop must block start")
	}
	close(pending)
	if startBlockedByStop() {
		t.Fatal("quiesced stop must allow start")
	}
	if stopPending != nil {
		t.Fatal("stopPending not cleared after quiesce")
	}
}

func TestManualTunnelRefreshQuickOnly(t *testing.T) {
	on := true
	e := &engine{
		quit: make(chan struct{}), tunnelRestart: make(chan uint64, 1),
		saved: settings{TunnelEnable: &on}, tunnelFixed: true,
	}
	why := e.restartTunnelManual()
	if why == "" || !strings.Contains(why, "固定隧道") {
		t.Fatalf("fixed manual refresh not refused honestly: %q", why)
	}
	if e.tunnelRestartGen != 0 {
		t.Fatal("fixed manual refresh queued a restart")
	}
	// Degraded-to-quick / quick form: manual refresh works.
	e.tunnelFixed = false
	if why := e.restartTunnelManual(); why != "" {
		t.Fatalf("quick manual refresh refused: %s", why)
	}
	if e.tunnelRestartGen != 1 {
		t.Fatalf("quick refresh gen = %d, want 1", e.tunnelRestartGen)
	}
}

func TestEmptyNodeSetRefusedPublish(t *testing.T) {
	e := &engine{
		quit: make(chan struct{}), coreHealthy: true,
		st: &state{UUID: "00000000-0000-4000-8000-000000000001", VariantSalt: "0123456789abcdef"},
	}
	if links := e.nodes(); len(links) != 0 {
		t.Fatalf("unready links = %d, want 0", len(links))
	}
	b := e.bundle()
	if len(b.links) != 0 || b.snap.tgReady() {
		t.Fatal("empty bundle must not be TG-ready")
	}
	if s := e.snapshot(); s.nodeReady || s.tunnelUp {
		t.Fatal("empty snapshot claims ready")
	}
}
