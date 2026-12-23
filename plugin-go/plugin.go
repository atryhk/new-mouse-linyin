package main

/*
#include <stdlib.h>
#include <string.h>
*/
import "C"

import (
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"net"
	"os"
	"runtime/debug"
	"strconv"
	"strings"
	"sync"
	"unsafe"
)

// Generic plugin lifecycle driven by the launcher. The launcher
// passes only generic fields (port, data directory, server tag);
// settings are opaque key/value pairs forwarded to the engine
// configuration unchanged. Connection hand-over feeds the
// engine's own front-door classification, so every special
// behaviour lives inside the plugin, not the launcher.

var (
	pluginMu       sync.Mutex
	pluginStarted  bool
	pluginAccepted int64
)

//export plugin_start
func plugin_start(configJSON *C.char) C.int {
	pluginMu.Lock()
	defer pluginMu.Unlock()
	if pluginStarted {
		return 0
	}
	var cfg struct {
		Port     int               `json:"port"`
		DataDir  string            `json:"data_dir"`
		Settings map[string]string `json:"settings"`
	}
	if err := json.Unmarshal([]byte(C.GoString(configJSON)), &cfg); err != nil {
		return -1
	}
	debug.SetMemoryLimit(64 << 20) // small-host budget
	debug.SetGCPercent(50)
	if cfg.Port > 0 {
		os.Setenv("PORT", strconv.Itoa(cfg.Port))
	}
	if cfg.DataDir != "" {
		_ = os.Chdir(cfg.DataDir)
	}
	for k, v := range cfg.Settings {
		os.Setenv(strings.ToUpper(k), v)
	}
	if rc := engineStart(); rc != 0 {
		return rc
	}
	pluginStarted = true
	return 0
}

//export plugin_stop
func plugin_stop() C.int {
	pluginMu.Lock()
	defer pluginMu.Unlock()
	if !pluginStarted {
		return 0
	}
	// Reverse-order engine shutdown (front -> origin -> core
	// -> browser, background loops quiesced) so a panel stop
	// reaps engine children instead of orphaning them.
	engineStop()
	pluginStarted = false
	return 0
}

type prependConn struct {
	net.Conn
	r io.Reader
}

func (c *prependConn) Read(b []byte) (int, error) { return c.r.Read(b) }

//export plugin_accept
func plugin_accept(fd C.int, peeked *C.uchar, peekedLen C.int) C.int {
	f := os.NewFile(uintptr(fd), "conn")
	if f == nil {
		return -1
	}
	conn, err := net.FileConn(f)
	f.Close()
	if err != nil {
		return -1
	}
	head := C.GoBytes(unsafe.Pointer(peeked), peekedLen)
	wrapped := &prependConn{Conn: conn,
		r: io.MultiReader(bytes.NewReader(head), conn)}
	pluginMu.Lock()
	pluginAccepted++
	pluginMu.Unlock()
	gMu.Lock()
	e := g
	gMu.Unlock()
	if e == nil {
		body := "not found\n"
		fmt.Fprintf(conn, "HTTP/1.1 404 Not Found\r\n"+
			"Content-Type: text/plain\r\nContent-Length: 10\r\n"+
			"Connection: close\r\n\r\n%s", body)
		conn.Close()
		return 0
	}
	e.mu.Lock()
	cl := e.frontCL
	e.mu.Unlock()
	if cl == nil {
		conn.Close()
		return 0
	}
	go e.frontConn(wrapped, cl)
	return 0
}

//export plugin_status
func plugin_status(out *C.char, outLen C.int) C.int {
	pluginMu.Lock()
	accepted, started := pluginAccepted, pluginStarted
	pluginMu.Unlock()
	raw := fmt.Sprintf(`{"started":%v,"accepted":%d,"engine":%s}`,
		started, accepted, statusJSON())
	if int(outLen) <= len(raw) {
		return -1
	}
	dst := unsafe.Slice((*byte)(unsafe.Pointer(out)), int(outLen))
	copy(dst, raw)
	dst[len(raw)] = 0
	return C.int(len(raw))
}

// ---- game half: tick / match / settle (merged, one thick file) ----

//export game_plugin_version
func game_plugin_version() C.int { return 2 }

//export game_tick
func game_tick(players, seed, steps C.int) C.int {
	p := int(players)
	if p < 1 {
		p = 1
	}
	if p > 512 {
		p = 512
	}
	s := int(steps)
	if s < 1 {
		s = 1
	}
	if s > 100000 {
		s = 100000
	}
	type entity struct{ x, y, vx, vy, hp int32 }
	e := make([]entity, p)
	rng := uint32(seed)*2654435761 + 97
	next := func() uint32 { rng = rng*1664525 + 1013904223; return rng }
	for i := range e {
		e[i].x = int32(next() % 1000)
		e[i].y = int32(next() % 1000)
		e[i].vx = int32(next()%7) - 3
		e[i].vy = int32(next()%7) - 3
		e[i].hp = 100
	}
	for step := 0; step < s; step++ {
		for i := range e {
			e[i].x += e[i].vx
			e[i].y += e[i].vy
			if e[i].x < 0 || e[i].x > 1000 {
				e[i].vx = -e[i].vx
			}
			if e[i].y < 0 || e[i].y > 1000 {
				e[i].vy = -e[i].vy
			}
			if e[i].x < 0 {
				e[i].x = 0
			}
			if e[i].x > 1000 {
				e[i].x = 1000
			}
			if e[i].y < 0 {
				e[i].y = 0
			}
			if e[i].y > 1000 {
				e[i].y = 1000
			}
		}
		for i := 0; i+1 < p; i += 2 {
			dx, dy := e[i].x-e[i+1].x, e[i].y-e[i+1].y
			if dx*dx+dy*dy < 100 {
				e[i].hp--
				e[i+1].hp--
			}
		}
	}
	var sum int64
	for i := range e {
		sum += int64(e[i].x)*3 + int64(e[i].y)*5 + int64(e[i].hp)
	}
	return C.int(sum & 0x7fffffff)
}

//export game_match
func game_match(a, b C.int) C.int {
	gap := int(a) - int(b)
	if gap < 0 {
		gap = -gap
	}
	q := 100 - gap/10
	if q < 0 {
		q = 0
	}
	return C.int(q)
}

//export game_settle
func game_settle(score, moves C.int) C.int {
	if score < 0 || moves < 0 {
		return -1
	}
	if moves == 0 {
		if score == 0 {
			return 0
		}
		return -1
	}
	if int64(score) > int64(moves)*131072 {
		return -1
	}
	return score
}
