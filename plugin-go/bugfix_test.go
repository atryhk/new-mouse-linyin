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
