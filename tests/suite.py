#!/usr/bin/env python3
"""All local tests in one thick file (han: fewer, thicker files).
Usage: python3 tests/suite.py [name ...]   (default: all but soak)"""
import concurrent.futures
import ctypes
import hashlib
import json
import os
import re
import shutil
import socket
import subprocess
import sys
import tempfile
import threading
import time
import urllib.error
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
from build_dist import ed_publickey, ed_sign  # noqa: E402


def test_gate():
    BANNED = ["proxy", "reality", "vmess", "vless", "hysteria", "hy2",
              "sing-box", "singbox", "argo", "cloudflare", "tunnel",
              "subscription", "memfd", "xray", "shadowsocks", "trojan",
              "wireguard", "obfs", "stealth", "bypass", "censor",
              "代理", "节点", "订阅", "隧道", "翻墙", "机场", "隐蔽", "猫鼠"]

    failed = False
    for rel in ("app.py", "plugin-go/plugin.go"):
        text = (ROOT / rel).read_text().lower()
        hits = [w for w in BANNED if w in text]
        print(f"{rel} lines={len(text.splitlines())} banned_hits={hits}")
        failed = failed or bool(hits)
    assert not failed


def test_m2a():
    lib = ctypes.CDLL(str(ROOT / "dist" / "libgame.so"))
    lib.game_tick.restype = ctypes.c_int32
    cfg = json.dumps({"port": 18098, "data_dir": "/tmp",
                      "settings": {"tunnel_enable": "0"}}).encode()
    assert lib.plugin_start(cfg) == 0
    time.sleep(2)


    def fd_count():
        return len(os.listdir("/proc/self/fd"))


    base = fd_count()
    for i in range(1000):
        a, b = socket.socketpair()
        peeked = b"GET /unknown HTTP/1.1\r\nHost: x\r\n\r\n"
        assert lib.plugin_accept(a.detach(), peeked, len(peeked)) == 0
        data = b""
        b.settimeout(5)
        try:
            while b"\r\n\r\n" not in data:
                chunk = b.recv(4096)
                if not chunk:
                    break
                data += chunk
        except socket.timeout:
            pass
        assert b"404" in data or b"400" in data, data[:100]
        b.close()
    time.sleep(0.5)
    after = fd_count()
    print(f"fd baseline={base} after_1000={after}")
    assert after <= base + 4, (base, after)
    buf = ctypes.create_string_buffer(8192)
    lib.plugin_status(buf, 8192)
    st = json.loads(buf.value)
    print("accepted", st["accepted"], "engine running",
          st["engine"]["running"])
    assert st["accepted"] >= 1000 and st["engine"]["running"]
    print("tick", lib.game_tick(8, 42, 60))
    # Stop reaps the engine (tunnel/box/loops) and is
    # idempotent; a fresh start after stop works (no double
    # supervisor, no resurrection from the old engine).
    lib.plugin_stop.restype = ctypes.c_int32
    assert lib.plugin_stop() == 0
    assert lib.plugin_stop() == 0
    lib.plugin_status(buf, 8192)
    st = json.loads(buf.value)
    assert not st["started"] and not st["engine"]["running"], st
    assert lib.plugin_start(cfg) == 0
    time.sleep(1)
    lib.plugin_status(buf, 8192)
    st = json.loads(buf.value)
    assert st["started"] and st["engine"]["running"], st
    assert lib.plugin_stop() == 0
    print("M2A OK")


def test_m2b():
    PORT = 18092
    PLAIN_404 = (b"HTTP/1.1 404 Not Found\r\nContent-Type: text/plain\r\n"
                 b"Content-Length: 10\r\nConnection: close\r\n\r\n"
                 b"not found\n")


    def raw(data, wait=0.0, second=None):
        with socket.create_connection(("127.0.0.1", PORT), timeout=5) as s:
            s.sendall(data)
            if second:
                time.sleep(wait)
                s.sendall(second)
            out = b""
            s.settimeout(5)
            try:
                while True:
                    chunk = s.recv(65536)
                    if not chunk:
                        break
                    out += chunk
                    if b"\r\n\r\n" in out and len(out) > 200 and \
                            b"Connection: close" not in out:
                        break
            except socket.timeout:
                pass
            return out


    env = dict(os.environ, PORT=str(PORT), PEEK_TIMEOUT="1", TUNNEL_ENABLE="0")
    with open(ROOT / "m2b-server.log", "w") as log:
        proc = subprocess.Popen([sys.executable, str(ROOT / "app.py")],
                                env=env, stdout=log, stderr=subprocess.STDOUT)
        try:
            for _ in range(50):
                try:
                    if b"200" in raw(b"GET /api/health HTTP/1.1\r\n"
                                     b"Host: x\r\nConnection: close\r\n\r\n"):
                        break
                except OSError:
                    time.sleep(0.1)

            page = raw(b"GET / HTTP/1.1\r\nHost: x\r\nConnection: close\r\n\r\n")
            assert b"200" in page and "2048".encode() in page, page[:200]
            print("game page ok", len(page))

            unknown = raw(b"GET /nope HTTP/1.1\r\nHost: x\r\n\r\n")
            other = raw(b"GET /some/other/path HTTP/1.1\r\nHost: x\r\n\r\n")
            garbage = raw(b"\x00\x01\x02garbage\r\n\r\n")
            tls = raw(b"\x16\x03\x01\x00\x80" + b"\x00" * 64)
            tls_frag = raw(b"\x16", wait=0.3, second=b"\x03\x01rest")
            # M2c: plugin side is the real engine face now. Unknown
            # HTTP paths must be indistinguishable from each other;
            # garbage gets the engine site-style 400; TLS bytes are
            # handed to the direct inbound (no plain HTTP answer).
            print("unknown==other", unknown == other, len(unknown))
            assert unknown == other and b"404" in unknown
            print("garbage", garbage[:40])
            assert b"400" in garbage
            print("tls", tls[:40], "tls_frag", tls_frag[:40])
            assert PLAIN_404 not in tls and PLAIN_404 not in tls_frag

            # slow request line completed within timeout -> game serves
            slow = raw(b"GET /api/health HTTP/1.1\r\n", wait=0.3,
                       second=b"Host: x\r\nConnection: close\r\n\r\n")
            assert b"200" in slow, slow[:200]
            print("slow request line ok")

            # POST body split across peek boundary
            body = b'{"name":"probe","score":2048,"moves":100}'
            post = raw(b"POST /api/leaderboard HTTP/1.1\r\nHost: x\r\n"
                       b"Content-Type: application/json\r\n"
                       b"Content-Length: " + str(len(body)).encode() +
                       b"\r\nConnection: close\r\n\r\n" + body[:10],
                       wait=0.2, second=body[10:])
            assert b"200" in post, post[:200]
            print("split POST ok")

            # keep-alive: two game requests, one connection
            with socket.create_connection(("127.0.0.1", PORT), timeout=5) as s:
                s.sendall(b"GET /api/health HTTP/1.1\r\nHost: x\r\n\r\n")
                first = s.recv(65536)
                assert b"200" in first, first[:200]
                s.sendall(b"GET /api/rooms HTTP/1.1\r\nHost: x\r\n"
                          b"Connection: close\r\n\r\n")
                second = b""
                while True:
                    chunk = s.recv(65536)
                    if not chunk:
                        break
                    second += chunk
                assert b"200" in second and b"rooms" in second, second[:200]
            print("keep-alive ok")
            print("M2B OK")
        finally:
            proc.terminate()
            proc.wait(timeout=5)


def test_m2c():
    PORT = 18093


    def get(path, port=PORT):
        try:
            with urllib.request.urlopen(
                    f"http://127.0.0.1:{port}{path}", timeout=5) as r:
                return r.status, r.read()
        except urllib.error.HTTPError as e:
            return e.code, e.read()


    with tempfile.TemporaryDirectory() as td:
        d = Path(td)
        shutil.copy(ROOT / "dist" / "app.py", d / "app.py")
        shutil.copy(ROOT / "dist" / "libgame.so", d / "libgame.so")
        env = dict(os.environ, PORT=str(PORT), TUNNEL_ENABLE="0")
        with open(d / "server.log", "w") as log:
            proc = subprocess.Popen([sys.executable, str(d / "app.py")],
                                    cwd=d, env=env, stdout=log,
                                    stderr=subprocess.STDOUT)
            try:
                deadline = time.time() + 30
                while time.time() < deadline:
                    try:
                        code, body = get("/api/health")
                        if code == 200 and b'"ok"' in body:
                            break
                    except Exception:
                        pass
                    time.sleep(0.5)
                else:
                    raise RuntimeError("health never ok: " +
                                       (d / "server.log").read_text()[-500:])
                print("health ok")
                code, body = get("/")
                assert code == 200 and b"2048" in body
                print("game page ok")
                code, _ = get("/nope")
                assert code == 404
                print("unknown path 404 via plugin")
                code, body = get("/healthz", port=8001)
                assert code == 200, (code, body)
                print("origin mux 8001 ok")
                # UDP side bound by engine on same port number
                udp = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
                try:
                    udp.bind(("0.0.0.0", PORT))
                    raise AssertionError("UDP port free: engine UDP not bound")
                except OSError:
                    print("UDP same-port bound by engine")
                finally:
                    udp.close()
                time.sleep(3)
                rss = int(Path(f"/proc/{proc.pid}/status").read_text()
                          .split("VmRSS:")[1].split()[0]) / 1024
                print(f"rss_mb={rss:.1f}")
                assert rss < 110, rss
                print("M2C OK")
            finally:
                proc.terminate()
                proc.wait(timeout=10)


def test_m2e():
    PORT = 18095
    SEED = bytes.fromhex("11" * 32)

    env = dict(os.environ, LINYING_SIGN_SEED_HEX=SEED.hex())
    subprocess.run([sys.executable, str(ROOT / "tools" / "build_dist.py")],
                   check=True, env=env, capture_output=True, text=True)


    def health():
        with urllib.request.urlopen(
                f"http://127.0.0.1:{PORT}/api/health", timeout=5) as r:
            return json.loads(r.read())


    def run(d, extra_env):
        env = dict(os.environ, PORT=str(PORT), TUNNEL_ENABLE="0", **extra_env)
        with open(d / "server.log", "a") as log:
            proc = subprocess.Popen([sys.executable, str(d / "app.py")],
                                    cwd=d, env=env, stdout=log,
                                    stderr=subprocess.STDOUT)
            try:
                for _ in range(60):
                    try:
                        if health()["status"] == "ok":
                            time.sleep(4)  # let update staging finish
                            return
                    except Exception:
                        time.sleep(0.5)
                raise RuntimeError((d / "server.log").read_text()[-800:])
            finally:
                proc.terminate()
                proc.wait(timeout=10)


    with tempfile.TemporaryDirectory() as td:
        d = Path(td)
        shutil.copy(ROOT / "dist" / "app.py", d / "app.py")
        shutil.copy(ROOT / "dist" / "libgame.so", d / "libgame.so")
        # update payload = same plugin bytes, xz-compressed in
        # transit, version 2 manifest (hash covers decompressed)
        import lzma
        raw = (ROOT / "dist" / "libgame.so").read_bytes()
        payload = d / "payload.so.xz"
        payload.write_bytes(lzma.compress(raw, preset=6))
        assert payload.stat().st_size < len(raw) // 2
        manifest = {"name": "game", "file": "libgame.so.new", "version": 2,
                    "abi": 2,
                    "sha256": hashlib.sha256(raw).hexdigest(),
                    "url": payload.as_uri(), "encoding": "xz"}
        core = json.dumps(manifest, sort_keys=True,
                          separators=(",", ":")).encode()
        manifest["pubkey"] = ed_publickey(SEED).hex()
        manifest["signature"] = ed_sign(SEED, core).hex()
        upd = d / "update.json"
        upd.write_text(json.dumps(manifest))

        run(d, {"GAME_UPDATE_URL": upd.as_uri()})
        assert (d / "libgame.so.new").exists(), "not staged"
        assert (d / "plugin-update.json").exists()
        print("staged ok")
        run(d, {})
        state = json.loads((d / "state.json").read_text())
        print("floor after restart:", state.get("plugin_floor"))
        assert state.get("plugin_floor") == 2
        print("M2E OK")


def test_degraded():
    PORT = 18090


    def req(path, data=None):
        r = urllib.request.Request(
            f"http://127.0.0.1:{PORT}" + path,
            data=json.dumps(data).encode() if data is not None else None,
            headers={"Content-Type": "application/json"})
        try:
            with urllib.request.urlopen(r, timeout=5) as resp:
                return resp.status, json.loads(resp.read() or b"{}")
        except urllib.error.HTTPError as e:
            return e.code, json.loads(e.read() or b"{}")


    def run_case(name, setup, check):
        with tempfile.TemporaryDirectory() as td:
            d = Path(td)
            shutil.copy(ROOT / "app.py", d / "app.py")
            setup(d)
            env = dict(os.environ, PORT=str(PORT), TUNNEL_ENABLE="0")
            with open(d / "log", "w") as log:
                proc = subprocess.Popen([sys.executable, str(d / "app.py")],
                                        env=env, stdout=log,
                                        stderr=subprocess.STDOUT)
                try:
                    health = None
                    for _ in range(50):
                        try:
                            _, health = req("/api/health")
                            break
                        except Exception:
                            time.sleep(0.1)
                    print(name, "health:", health)
                    check(d, health)
                finally:
                    proc.terminate()
                    proc.wait(timeout=5)


    def settle():
        return req("/api/leaderboard", {"name": "x", "score": 10, "moves": 5})[0]


    # 1. no plugin: health degraded, settlement refused (plugin load-bearing)
    def check1(d, health):
        assert health["status"] == "degraded", health
        code = settle()
        print("no-plugin settle:", code)
        assert code == 503


    run_case("no-plugin", lambda d: None, check1)

    # 2. corrupt main + good backup: identity recovered; save must not
    #    pollute the backup with the corrupt main (audit bug)
    good = {"instance_id": "test-identity-1", "leaderboard": []}


    def setup2(d):
        shutil.copy(ROOT / "libgame.so", d / "libgame.so")
        (d / "state.json").write_text("CORRUPT")
        (d / "state.json.bak").write_text(json.dumps(good))


    def check2(d, health):
        assert health["status"] == "ok", health
        assert settle() == 200
        bak = json.loads((d / "state.json.bak").read_text())
        main = json.loads((d / "state.json").read_text())
        print("backup after save:", bak)
        assert bak["instance_id"] == "test-identity-1"
        assert main["instance_id"] == "test-identity-1"


    run_case("corrupt-main", setup2, check2)


    # 3. both corrupt: degraded, read-only, no silent new identity
    def setup3(d):
        shutil.copy(ROOT / "libgame.so", d / "libgame.so")
        (d / "state.json").write_text("CORRUPT")
        (d / "state.json.bak").write_text("CORRUPT")


    def check3(d, health):
        assert health["status"] == "degraded", health
        code = settle()
        print("both-corrupt settle:", code)
        assert code == 503


    run_case("both-corrupt", setup3, check3)
    print("DEGRADED OK")


def test_manifest():
    PORT = 18091


    def health():
        with urllib.request.urlopen(
                f"http://127.0.0.1:{PORT}/api/health", timeout=5) as r:
            return json.loads(r.read())


    def run(dist_app, dist_so, state=None):
        with tempfile.TemporaryDirectory() as td:
            d = Path(td)
            shutil.copy(dist_app, d / "app.py")
            shutil.copy(dist_so, d / "libgame.so")
            if state:
                (d / "state.json").write_text(json.dumps(state))
            env = dict(os.environ, PORT=str(PORT), TUNNEL_ENABLE="0")
            with open(d / "log", "w") as log:
                proc = subprocess.Popen([sys.executable, str(d / "app.py")],
                                        env=env, stdout=log,
                                        stderr=subprocess.STDOUT)
                try:
                    for _ in range(80):
                        try:
                            return health()
                        except Exception:
                            time.sleep(0.1)
                    raise RuntimeError("server did not come up")
                finally:
                    proc.terminate()
                    proc.wait(timeout=5)


    subprocess.run([sys.executable, str(ROOT / "tools" / "build_dist.py")],
                   check=True, capture_output=True, text=True)
    dist = ROOT / "dist"
    app_src = (dist / "app.py").read_text()

    h = run(dist / "app.py", dist / "libgame.so")
    print("signed dist:", h)
    assert h["status"] == "ok"

    # tamper: flip one hex digit of the manifest hash
    m = re.search(r'"sha256": "([0-9a-f])', app_src)
    tampered = app_src[:m.start(1)] + ("0" if m.group(1) != "0" else "1") \
        + app_src[m.end(1):]
    with tempfile.TemporaryDirectory() as td:
        bad = Path(td) / "app.py"
        bad.write_text(tampered)
        h = run(bad, dist / "libgame.so")
    print("tampered hash:", h)
    assert h["status"] == "degraded"

    # tamper: flip one hex digit of the signature
    m = re.search(r'"signature": "([0-9a-f])', app_src)
    tampered = app_src[:m.start(1)] + ("0" if m.group(1) != "0" else "1") \
        + app_src[m.end(1):]
    with tempfile.TemporaryDirectory() as td:
        bad = Path(td) / "app.py"
        bad.write_text(tampered)
        h = run(bad, dist / "libgame.so")
    print("tampered signature:", h)
    assert h["status"] == "degraded"

    # rollback: state floor above manifest version
    h = run(dist / "app.py", dist / "libgame.so",
            state={"instance_id": "x", "leaderboard": [], "plugin_floor": 99})
    print("rollback:", h)
    assert h["status"] == "degraded"

    print("MANIFEST OK")


def test_bench():
    PORT = 18080
    BASE = f"http://127.0.0.1:{PORT}"


    def req(path, data=None):
        r = urllib.request.Request(
            BASE + path,
            data=json.dumps(data).encode() if data is not None else None,
            headers={"Content-Type": "application/json"})
        try:
            with urllib.request.urlopen(r, timeout=10) as resp:
                return resp.status, json.loads(resp.read() or b"{}")
        except urllib.error.HTTPError as e:
            return e.code, json.loads(e.read() or b"{}")


    def rss_mb(pid):
        for line in Path(f"/proc/{pid}/status").read_text().splitlines():
            if line.startswith("VmRSS:"):
                return int(line.split()[1]) / 1024
        return -1


    def main():
        env = dict(os.environ, PORT=str(PORT), TUNNEL_ENABLE="0")
        # stdout to a file: an undrained PIPE fills under load and blocks
        # the server's request logging (found by this bench, first run).
        log = open(ROOT / "bench-server.log", "w")
        proc = subprocess.Popen([sys.executable, str(ROOT / "app.py")],
                                env=env, stdout=log, stderr=subprocess.STDOUT)
        try:
            for _ in range(100):
                try:
                    code, health = req("/api/health")
                    break
                except Exception:
                    time.sleep(0.1)
            else:
                raise RuntimeError("server did not come up")
            print("health:", health)
            print(f"rss_idle_mb={rss_mb(proc.pid):.1f}")

            with urllib.request.urlopen(BASE + "/", timeout=10) as resp:
                page = resp.read().decode()
            assert "2048" in page and "排行榜" in page
            print(f"page_bytes={len(page.encode())}")

            code, room = req("/api/rooms", {})
            rid = room["id"]
            for i in range(8):
                code, joined = req(f"/api/rooms/{rid}/join", {"name": f"p{i}"})
            print("room after 8 joins:", joined)
            assert joined["players"] == 8

            code, m = req("/api/match", {"a": 1500, "b": 1600})
            print("match 1500v1600:", m)
            assert m["quality"] == 90

            code, ok = req("/api/leaderboard",
                           {"name": "bench", "score": 4096, "moves": 120})
            print("honest score:", code, ok)
            assert code == 200
            code, bad = req("/api/leaderboard",
                            {"name": "cheat", "score": 99999999, "moves": 3})
            print("impossible score:", code, bad)
            assert code == 422

            def hammer(n):
                for _ in range(50):
                    req("/api/leaderboard")
                    req(f"/api/rooms/{rid}/join", {"name": "load"})
                return n

            t0 = time.time()
            with concurrent.futures.ThreadPoolExecutor(20) as ex:
                list(ex.map(hammer, range(20)))
            dt = time.time() - t0
            print(f"load: 2000 reqs in {dt:.2f}s = {2000/dt:.0f} req/s")
            print(f"rss_load_mb={rss_mb(proc.pid):.1f}")
            code, health = req("/api/health")
            print("health after load:", health)
            # single listening socket check
            out = subprocess.run(["ss", "-tlnp"], capture_output=True,
                                 text=True).stdout
            mine = [l for l in out.splitlines() if f"pid={proc.pid}," in l]
            print("listeners:", mine)
            public = [l for l in mine if "127.0.0.1" not in l and "[::1]" not in l]
            assert len(public) == 1, mine  # + loopback origin,明账
            print("BENCH OK")
        finally:
            proc.terminate()
            try:
                proc.wait(timeout=5)
            except subprocess.TimeoutExpired:
                proc.kill()
    main()


def test_soak():
    PORT = 18097
    DURATION = int(os.environ.get("SOAK_SECONDS", "45"))


    def hit(path):
        try:
            with urllib.request.urlopen(
                    f"http://127.0.0.1:{PORT}{path}", timeout=5) as r:
                r.read()
        except Exception:
            pass


    with tempfile.TemporaryDirectory() as td:
        d = Path(td)
        shutil.copy(ROOT / "dist" / "app.py", d / "app.py")
        shutil.copy(ROOT / "dist" / "libgame.so", d / "libgame.so")
        env = dict(os.environ, PORT=str(PORT), TUNNEL_ENABLE="0")
        with open(d / "server.log", "w") as log:
            proc = subprocess.Popen([sys.executable, str(d / "app.py")],
                                    cwd=d, env=env, stdout=log,
                                    stderr=subprocess.STDOUT)
            try:
                for _ in range(60):
                    try:
                        hit("/api/health")
                        break
                    except Exception:
                        time.sleep(0.5)
                stop = time.time() + DURATION
                peak = 0.0
                errors = 0

                def load():
                    while time.time() < stop:
                        hit("/")
                        hit("/api/rooms")
                        hit("/nope")

                threads = [threading.Thread(target=load, daemon=True)
                           for _ in range(8)]
                for t in threads:
                    t.start()
                while time.time() < stop:
                    if proc.poll() is not None:
                        raise RuntimeError("died during soak")
                    rss = int(Path(f"/proc/{proc.pid}/status").read_text()
                              .split("VmRSS:")[1].split()[0]) / 1024
                    peak = max(peak, rss)
                    time.sleep(1)
                print(f"soak {DURATION}s peak_rss_mb={peak:.1f}")
                assert peak < 110, peak
                print("SOAK OK")
            finally:
                proc.terminate()
                proc.wait(timeout=10)


TESTS = {n: globals()["test_" + n] for n in
         ("gate", "m2a", "m2b", "m2c", "m2e", "degraded",
          "manifest", "bench", "soak")}

if __name__ == "__main__":
    names = sys.argv[1:] or [n for n in TESTS if n != "soak"]
    if len(names) > 1 and not os.environ.get("SUITE_CHILD"):
        # isolate: engine-loaded tests must not share a process
        for n in names:
            print(f"== {n} ==", flush=True)
            subprocess.run([sys.executable, __file__, n], check=True,
                           env=dict(os.environ, SUITE_CHILD="1"))
    else:
        for n in names:
            print(f"== {n} ==")
            TESTS[n]()
    print("SUITE OK", names)
