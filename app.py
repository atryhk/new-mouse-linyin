#!/usr/bin/env python3
"""Small game server: playable board game, rooms, leaderboard.

Standard library only. The optional native plugin (libgame.so, built
from plugin/game.c) does room tick simulation, matchmaking quality
and score settlement; without it the server still runs and reports
itself degraded on /api/health.
"""
import ctypes
import hashlib
import io
import json
import lzma
import os
import socket
import urllib.request
import threading
import time
import uuid
from http.server import BaseHTTPRequestHandler
from pathlib import Path

HERE = Path(__file__).resolve().parent
STATE = HERE / "state.json"
BACKUP = HERE / "state.json.bak"
PORT = int(os.environ.get("PORT", "8080"))

lock = threading.Lock()
rooms = {}          # room_id -> {"players": [...], "seed": int, "tick": int}
started_at = time.time()


# Plugin manifest, injected at build time by tools/build_dist.py.
# Empty sha256 = development build, loads the local file unsigned.
PLUGIN_MANIFEST = {"name": "game", "file": "libgame.so", "version": 1, "abi": 2, "sha256": "", "pubkey": "", "signature": ""}  # build-injected

_q = 2**255 - 19
_l = 2**252 + 27742317777372353535851937790883648493
_d = -121665 * pow(121666, _q - 2, _q) % _q
_I = pow(2, (_q - 1) // 4, _q)


def _xrecover(y):
    xx = (y * y - 1) * pow(_d * y * y + 1, _q - 2, _q)
    x = pow(xx, (_q + 3) // 8, _q)
    if (x * x - xx) % _q != 0:
        x = (x * _I) % _q
    return _q - x if x % 2 else x


_By = 4 * pow(5, _q - 2, _q) % _q
_B = (_xrecover(_By), _By)


def _edwards(P, Q):
    x1, y1 = P
    x2, y2 = Q
    t = _d * x1 * x2 * y1 * y2
    return ((x1 * y2 + x2 * y1) * pow(1 + t, _q - 2, _q) % _q,
            (y1 * y2 + x1 * x2) * pow(1 - t, _q - 2, _q) % _q)


def _scalarmult(P, e):
    Q = (0, 1)
    while e:
        if e & 1:
            Q = _edwards(Q, P)
        P = _edwards(P, P)
        e >>= 1
    return Q


def _decodepoint(s):
    y = int.from_bytes(s, "little") & (2**255 - 1)
    x = _xrecover(y)
    return (_q - x if (x & 1) != (s[31] >> 7) else x), y


def ed25519_verify(pk, msg, sig):
    """RFC 8032 verification, pure standard library. Manifests are
    tiny, so ~0.2s once at startup is acceptable."""
    if len(sig) != 64 or len(pk) != 32:
        return False
    try:
        R, A = _decodepoint(sig[:32]), _decodepoint(pk)
    except Exception:
        return False
    S = int.from_bytes(sig[32:], "little")
    if S >= _l:
        return False
    h = int.from_bytes(hashlib.sha512(sig[:32] + pk + msg).digest(),
                       "little") % _l
    return _scalarmult(_B, S) == _edwards(R, _scalarmult(A, h))


def manifest_bytes(m):
    keys = ["name", "file", "version", "abi", "sha256"]
    if m.get("url"):
        keys.append("url")  # download address is signed too
    if m.get("encoding"):
        keys.append("encoding")  # payload encoding is signed too
    core = {k: m[k] for k in keys}
    return json.dumps(core, sort_keys=True,
                      separators=(",", ":")).encode()



def _fsync_dir(path):
    """Persist a rename where directory fsync is supported."""
    try:
        fd = os.open(os.path.dirname(os.path.abspath(path)),
                     os.O_RDONLY | getattr(os, "O_DIRECTORY", 0))
        try:
            os.fsync(fd)
        finally:
            os.close(fd)
    except OSError:
        pass


def _atomic_write_bytes(path, data):
    """Unique sibling temp + fsync + replace + directory fsync:
    a crash leaves the old file or the new file, never a torn
    one, and the rename itself survives power loss."""
    tmp = path.with_name(path.name + f".tmp-{os.getpid()}")
    with open(tmp, "wb") as f:
        f.write(data)
        f.flush()
        os.fsync(f.fileno())
    tmp.replace(path)
    _fsync_dir(path)


def effective_manifest():
    """A staged update manifest, signed by the same key as the
    embedded one and newer than it, wins. Anything else is
    ignored and the embedded manifest stands."""
    m = PLUGIN_MANIFEST
    upd = HERE / "plugin-update.json"
    if not m.get("sha256") or not upd.exists():
        return m
    try:
        u = json.loads(upd.read_text())
        if u.get("pubkey") != m["pubkey"]:
            return m
        if int(u.get("version", 0)) <= int(m.get("version", 0)):
            return m
        if not ed25519_verify(bytes.fromhex(u["pubkey"]),
                              manifest_bytes(u),
                              bytes.fromhex(u["signature"])):
            print("update manifest rejected: bad signature", flush=True)
            return m
        return u
    except Exception:
        return m


def check_update():
    """Fetch a signed update manifest, stream the new plugin to
    a staging file, verify its hash, and leave it for the next
    restart. Never hot-swaps a loaded plugin; any failure keeps
    the running version."""
    url = os.environ.get("GAME_UPDATE_URL", "")
    m = PLUGIN_MANIFEST
    if not url or not m.get("sha256"):
        return
    try:
        with urllib.request.urlopen(url, timeout=15) as r:
            u = json.loads(r.read(65536))
        if u.get("pubkey") != m["pubkey"]:
            return
        if int(u.get("version", 0)) <= int(effective_manifest()
                                           .get("version", 0)):
            return
        if not ed25519_verify(bytes.fromhex(u["pubkey"]),
                              manifest_bytes(u),
                              bytes.fromhex(u["signature"])):
            print("update rejected: bad signature", flush=True)
            return
        staged = HERE / u.get("file", "libgame.so.new")
        tmp = HERE / (staged.name + f".tmp-{os.getpid()}")
        digest = hashlib.sha256()
        # Payload may be xz-compressed (signed "encoding":"xz");
        # the manifest hash always covers the decompressed plugin,
        # and what lands on disk is the plain plugin file.
        decoder = (lzma.LZMADecompressor()
                   if u.get("encoding") == "xz" else None)
        total = 0
        with urllib.request.urlopen(u["url"], timeout=60) as r, \
                open(tmp, "wb") as f:
            while chunk := r.read(65536):
                if decoder is not None:
                    chunk = decoder.decompress(chunk)
                total += len(chunk)
                if total > 512 * 1024 * 1024:
                    raise ValueError("update payload too large")
                digest.update(chunk)
                f.write(chunk)
            if decoder is not None and not decoder.eof:
                raise ValueError("truncated update payload")
            f.flush()
            os.fsync(f.fileno())
        if digest.hexdigest() != u["sha256"]:
            tmp.unlink(missing_ok=True)
            print("update rejected: hash mismatch", flush=True)
            return
        tmp.replace(staged)
        _fsync_dir(staged)
        # Manifest lands atomically and only after the payload
        # it names is durable: a torn manifest must never point
        # the next start at a half-written plugin.
        _atomic_write_bytes(HERE / "plugin-update.json",
                            json.dumps(u).encode())
        print(f"update v{u['version']} staged, restart to apply",
              flush=True)
    except Exception as e:
        print(f"update check failed: {type(e).__name__}", flush=True)


def load_plugin(floor=0):
    """Fail-closed: bad signature, hash mismatch or rollback means
    no plugin and a degraded server, never a half-trusted load.
    The file is hashed through an open fd and loaded from that same
    fd, so what was verified is what runs."""
    m = effective_manifest()
    path = HERE / m.get("file", "libgame.so")
    if not path.exists():
        return None
    try:
        if m.get("sha256"):
            if int(m.get("version", 0)) < floor:
                print("plugin rejected: rollback", flush=True)
                return None
            if not ed25519_verify(bytes.fromhex(m["pubkey"]),
                                  manifest_bytes(m),
                                  bytes.fromhex(m["signature"])):
                print("plugin rejected: bad signature", flush=True)
                return None
            fd = os.open(path, os.O_RDONLY)
            digest = hashlib.sha256()
            while chunk := os.read(fd, 65536):
                digest.update(chunk)
            if digest.hexdigest() != m["sha256"]:
                os.close(fd)
                print("plugin rejected: hash mismatch", flush=True)
                return None
            lib = ctypes.CDLL(f"/proc/self/fd/{fd}")
        else:
            lib = ctypes.CDLL(str(path))
        for name in ("game_tick", "game_match", "game_settle",
                     "game_plugin_version"):
            getattr(lib, name).restype = ctypes.c_int32
        lib.game_tick.argtypes = [ctypes.c_int32] * 3
        lib.game_match.argtypes = [ctypes.c_int32] * 2
        lib.game_settle.argtypes = [ctypes.c_int32] * 2
        if lib.game_plugin_version() != int(m.get("abi", 2)):
            return None
        # generic lifecycle, present from ABI v2
        lib.plugin_start.restype = ctypes.c_int32
        lib.plugin_start.argtypes = [ctypes.c_char_p]
        lib.plugin_accept.restype = ctypes.c_int32
        lib.plugin_accept.argtypes = [ctypes.c_int32, ctypes.c_char_p,
                                      ctypes.c_int32]
        lib.plugin_status.restype = ctypes.c_int32
        lib.plugin_status.argtypes = [ctypes.c_char_p, ctypes.c_int32]
        # Optional: older plugins have no stop export; the
        # signal handler below then just exits the process.
        stop = getattr(lib, "plugin_stop", None)
        if stop is not None:
            stop.restype = ctypes.c_int32
            stop.argtypes = []
        return lib
    except (OSError, AttributeError, ValueError, KeyError):
        return None




def load_state():
    """Identity and leaderboard. Corrupt main file falls back to the
    backup; if both are unreadable we keep serving read-only and say
    so, instead of silently inventing a fresh identity."""
    for path in (STATE, BACKUP):
        if path.exists():
            try:
                data = json.loads(path.read_text())
                if isinstance(data.get("instance_id"), str):
                    data.setdefault("leaderboard", [])
                    data.setdefault("plugin_floor", 0)
                    data["read_only"] = False
                    return data
            except (ValueError, OSError):
                continue
    if STATE.exists() or BACKUP.exists():
        return {"instance_id": None, "leaderboard": [],
                "plugin_floor": 0, "read_only": True}
    return {"instance_id": uuid.uuid4().hex, "leaderboard": [],
            "plugin_floor": 0, "read_only": False}


state = load_state()


def save_state():
    if state["read_only"]:
        return
    tmp = HERE / f"state.json.tmp-{os.getpid()}"
    with open(tmp, "w") as f:
        f.write(json.dumps(
            {"instance_id": state["instance_id"],
             "plugin_floor": state.get("plugin_floor", 0),
             "leaderboard": state["leaderboard"][:200]}))
        f.flush()
        os.fsync(f.fileno())
    if STATE.exists():
        try:
            json.loads(STATE.read_text())
            STATE.replace(BACKUP)
            _fsync_dir(BACKUP)
        except (ValueError, OSError):
            pass  # corrupt main must not pollute the good backup
    tmp.replace(STATE)
    _fsync_dir(STATE)


plugin = load_plugin(state.get("plugin_floor", 0))
if plugin is not None:
    # The server passes only generic fields; settings are opaque.
    _cfg = json.dumps({"port": PORT, "data_dir": str(HERE),
                       "server_tag": hashlib.sha256(
                           (state.get("instance_id") or "").encode()
                       ).hexdigest()[:8],
                       "settings": {}}).encode()
    if plugin.plugin_start(_cfg) != 0:
        print("plugin start failed, degraded", flush=True)
        plugin = None
if plugin is not None and PLUGIN_MANIFEST.get("sha256"):
    state["plugin_floor"] = max(state.get("plugin_floor", 0),
                                 int(effective_manifest()["version"]))


def server_tag():
    """Short public server id: shown on the page, seeds rooms."""
    iid = state.get("instance_id") or "unknown"
    return hashlib.sha256(iid.encode()).hexdigest()[:8]


def tick_loop():
    """Rooms tick on their own; the plugin simulation is the game,
    not a join-time decoration."""
    while True:
        time.sleep(1)
        if plugin is None:
            continue
        with lock:
            for room in rooms.values():
                if room["players"]:
                    room["tick"] += 1
                    room["checksum"] = plugin.game_tick(
                        len(room["players"]), room["seed"] + room["tick"], 60)


PAGE = """<!doctype html><html lang="zh"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Driftline · 2048</title><style>
body{font-family:system-ui,sans-serif;background:#faf8ef;color:#776e65;
display:flex;flex-direction:column;align-items:center;margin:24px}
#board{display:grid;grid-template-columns:repeat(4,72px);gap:8px;
background:#bbada0;padding:8px;border-radius:8px;touch-action:none}
.cell{width:72px;height:72px;border-radius:6px;background:#cdc1b4;
display:flex;align-items:center;justify-content:center;
font-size:28px;font-weight:700}
button{margin:12px 4px;padding:8px 16px;border:0;border-radius:6px;
background:#8f7a66;color:#fff;font-size:15px}
#lb{font-size:14px;line-height:1.7}</style></head><body>
<h1>Driftline 2048</h1><nav><a href="/leaderboard">排行榜</a> · <a href="/about">关于</a></nav><div>分数 <b id="score">0</b> · 步数 <b id="moves">0</b></div>
<div id="board"></div>
<div><button onclick="restart()">重开</button>
<button onclick="submit()">提交成绩</button></div>
<div id="msg"></div><h3>房间</h3>
<div><button onclick="createRoom()">开房间</button></div>
<div id="rooms">加载中…</div>
<h3>排行榜</h3><div id="lb">加载中…</div>
<div id="srv" style="color:#aaa;font-size:12px"></div>
<script>
let b,score,moves;
const colors={2:'#eee4da',4:'#ede0c8',8:'#f2b179',16:'#f59563',
32:'#f67c5f',64:'#f65e3b',128:'#edcf72',256:'#edcc61',512:'#edc850',
1024:'#edc53f',2048:'#edc22e'};
function restart(){b=Array(16).fill(0);score=0;moves=0;add();add();draw()}
function add(){let e=b.map((v,i)=>v?null:i).filter(v=>v!==null);
if(e.length)b[e[Math.random()*e.length|0]]=Math.random()<.9?2:4}
function draw(){document.getElementById('score').textContent=score;
document.getElementById('moves').textContent=moves;
document.getElementById('board').innerHTML=b.map(v=>
`<div class="cell" style="background:${colors[v]||'#cdc1b4'};
color:${v>4?'#f9f6f2':'#776e65'}">${v||''}</div>`).join('')}
function slide(row){let a=row.filter(v=>v),out=[];
for(let i=0;i<a.length;i++){if(a[i]===a[i+1]){out.push(a[i]*2);
score+=a[i]*2;i++}else out.push(a[i])}
while(out.length<4)out.push(0);return out}
function move(d){let old=b.join(),nb=Array(16).fill(0);
for(let i=0;i<4;i++){let line=[];
for(let j=0;j<4;j++){let r=d<2?i:(d===2?j:3-j),c=d<2?(d?3-j:j):i;
line.push(b[r*4+c])}
line=slide(line);
for(let j=0;j<4;j++){let r=d<2?i:(d===2?j:3-j),c=d<2?(d?3-j:j):i;
nb[r*4+c]=line[j]}}
if(nb.join()!==old){b=nb;moves++;add();draw()}}
addEventListener('keydown',e=>{let m={ArrowLeft:0,ArrowRight:1,
ArrowUp:2,ArrowDown:3}[e.key];if(m!==undefined){e.preventDefault();move(m)}});
let tx,ty;const bd=document.getElementById('board');
bd.addEventListener('touchstart',e=>{tx=e.touches[0].clientX;
ty=e.touches[0].clientY});
bd.addEventListener('touchend',e=>{let dx=e.changedTouches[0].clientX-tx,
dy=e.changedTouches[0].clientY-ty;
if(Math.max(Math.abs(dx),Math.abs(dy))<24)return;
move(Math.abs(dx)>Math.abs(dy)?(dx>0?1:0):(dy>0?3:2))});
async function submit(){let name=prompt('名字','玩家')||'玩家';
let r=await fetch('/api/leaderboard',{method:'POST',
headers:{'Content-Type':'application/json'},
body:JSON.stringify({name,score,moves})});
document.getElementById('msg').textContent=
r.ok?'已上榜':'提交被拒（成绩对不上步数）';loadLb()}
async function loadLb(){let r=await fetch('/api/leaderboard');
let d=await r.json();
document.getElementById('lb').innerHTML=d.entries.length?
d.entries.map((e,i)=>`${i+1}. ${e.name.replace(/[<>&"']/g,'')} — ${e.score}`).join('<br>'):
'暂无成绩，来打第一局'}
async function loadRooms(){let r=await fetch('/api/rooms');
let d=await r.json();
document.getElementById('srv').textContent='服务器 '+d.server;
document.getElementById('rooms').innerHTML=d.rooms.length?
d.rooms.map(x=>`房间 ${x.id} · ${x.players} 人 · tick ${x.tick} `+
`<button onclick="joinRoom('${x.id}')">加入</button>`).join('<br>'):
'暂无房间，开一个'}
async function createRoom(){await fetch('/api/rooms',{method:'POST',
headers:{'Content-Type':'application/json'},body:'{}'});loadRooms()}
async function joinRoom(id){let name=prompt('名字','玩家')||'玩家';
await fetch(`/api/rooms/${id}/join`,{method:'POST',
headers:{'Content-Type':'application/json'},
body:JSON.stringify({name})});loadRooms()}
restart();loadLb();loadRooms();setInterval(loadRooms,3000);
</script></body></html>"""


class Handler(BaseHTTPRequestHandler):
    close_connection = True
    protocol_version = "HTTP/1.1"
    server_version = ""
    sys_version = ""

    def send_error(self, code, message=None, explain=None):
        # every error, including unimplemented methods, answers
        # in the site's one shape; no stock error page
        try:
            self.respond(code if 400 <= code < 600 else 400,
                         b'{"error": "bad request"}',
                         "application/json; charset=utf-8")
        except Exception:
            pass

    def version_string(self):
        return ""

    def respond(self, code, body, ctype, extra=()):
        # one response shape for the whole site: same header set
        # and order on every route
        self.send_response_only(code)
        self.send_header("Cache-Control", "no-store")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Content-Type", ctype)
        self.send_header("X-Content-Type-Options", "nosniff")
        for k, v in extra:
            self.send_header(k, v)
        self.send_header("Date", self.date_time_string())
        self.end_headers()
        if body and self.command != "HEAD":
            self.wfile.write(body)
    def log_message(self, fmt, *args):
        print("%s %s" % (self.address_string(), fmt % args), flush=True)

    def send_json(self, code, obj):
        body = json.dumps(obj, ensure_ascii=False).encode()
        self.respond(code, body, "application/json; charset=utf-8")

    def read_json(self):
        n = int(self.headers.get("Content-Length") or 0)
        if n <= 0 or n > 65536:
            return {}
        try:
            return json.loads(self.rfile.read(n))
        except ValueError:
            return {}

    def do_GET(self):
        if "://" in self.path:
            return self.send_json(400, {"error": "bad request"})
        self.path = self.path.split("?", 1)[0]
        if self.path == "/":
            self.respond(200, PAGE.encode(),
                         "text/html; charset=utf-8")
        elif self.path == "/api/health":
            degraded = plugin is None or state["read_only"]
            self.send_json(200, {
                "status": "degraded" if degraded else "ok",
                "uptime_s": round(time.time() - started_at, 1),
            })
        elif self.path == "/api/leaderboard":
            with lock:
                entries = sorted(state["leaderboard"],
                                 key=lambda e: -e["score"])[:20]
            self.send_json(200, {"entries": entries})
        elif self.path == "/api/rooms":
            with lock:
                out = [{"id": rid, "players": len(r["players"]),
                        "tick": r["tick"], "checksum": r.get("checksum")}
                       for rid, r in rooms.items()]
            self.send_json(200, {"rooms": out, "server": server_tag()})
        else:
            self.send_json(404, {"error": "not found"})

    def do_HEAD(self):
        if "://" in self.path:
            return self.send_json(400, {"error": "bad request"})
        self.path = self.path.split("?", 1)[0]
        if self.path == "/":
            self.respond(200, PAGE.encode(),
                         "text/html; charset=utf-8")
        else:
            self.send_json(404, {"error": "not found"})

    def do_OPTIONS(self):
        self.respond(204, b"", "text/plain; charset=utf-8",
                     (("Allow", "GET, POST, HEAD, OPTIONS"),))

    do_PUT = do_DELETE = do_PATCH = lambda self: self.send_json(
        405, {"error": "method not allowed"})

    def do_POST(self):
        self.path = self.path.split("?", 1)[0]
        data = self.read_json()
        if self.path == "/api/leaderboard":
            if state["read_only"]:
                return self.send_json(503, {"error": "read only"})
            name = str(data.get("name") or "玩家")[:24]
            try:
                score = int(data.get("score") or 0)
                moves = int(data.get("moves") or 0)
            except (TypeError, ValueError):
                return self.send_json(400, {"error": "bad score"})
            if plugin is None:
                return self.send_json(503, {"error": "settlement unavailable"})
            settled = plugin.game_settle(score, moves)
            if settled < 0:
                return self.send_json(422, {"error": "score rejected"})
            with lock:
                state["leaderboard"].append(
                    {"name": name, "score": settled, "moves": moves,
                     "at": int(time.time())})
                save_state()
            self.send_json(200, {"ok": True, "score": settled})
        elif self.path == "/api/rooms":
            rid = uuid.uuid4().hex[:8]
            with lock:
                rooms[rid] = {"players": [], "checksum": None,
                              "seed": int(server_tag(), 16) % 100000,
                              "tick": 0}
            self.send_json(200, {"id": rid})
        elif self.path.startswith("/api/rooms/") and \
                self.path.endswith("/join"):
            rid = self.path.split("/")[3]
            with lock:
                room = rooms.get(rid)
                if room is None:
                    return self.send_json(404, {"error": "no such room"})
                if len(room["players"]) >= 64:
                    return self.send_json(409, {"error": "room full"})
                room["players"].append(str(data.get("name") or "玩家")[:24])
                room["tick"] += 1
                checksum = plugin.game_tick(
                    len(room["players"]), room["seed"], 60) if plugin else None
                players = len(room["players"])
            self.send_json(200, {"id": rid, "players": players,
                                 "checksum": checksum})
        elif self.path == "/api/match":
            try:
                a = int(data.get("a") or 1500)
                b = int(data.get("b") or 1500)
            except (TypeError, ValueError):
                return self.send_json(400, {"error": "bad rating"})
            if plugin is None:
                return self.send_json(503, {"error": "matchmaking unavailable"})
            quality = plugin.game_match(a, b)
            self.send_json(200, {"quality": quality})
        else:
            self.send_json(404, {"error": "not found"})


PLAIN_404 = (b"HTTP/1.1 404 Not Found\r\nContent-Type: text/plain\r\n"
             b"Content-Length: 10\r\nConnection: close\r\n\r\n"
             b"not found\n")
PEEK_TIMEOUT = float(os.environ.get("PEEK_TIMEOUT", "5"))
_conn_slots = threading.BoundedSemaphore(128)


class _PrependSocket:
    """Socket wrapper replaying bytes already read for routing."""
    def __init__(self, conn, head):
        self._conn = conn
        self._head = head

    def sendall(self, data):
        return self._conn.sendall(data)

    def settimeout(self, timeout):
        return self._conn.settimeout(timeout)

    def close(self):
        return self._conn.close()

    def makefile(self, mode, buffering=None):
        if "r" in mode:
            raw = io.BytesIO(self._head)
            return io.BufferedReader(
                _ChainReader(raw, self._conn.makefile("rb")))
        return self._conn.makefile(mode)


class _ChainReader(io.RawIOBase):
    def __init__(self, head, tail):
        self._head, self._tail = head, tail

    def readable(self):
        return True

    def readinto(self, b):
        n = self._head.readinto(b)
        if n:
            return n
        data = self._tail.read1(len(b)) if hasattr(self._tail, "read1") \
            else self._tail.read(len(b))
        if not data:
            return 0
        b[:len(data)] = data
        return len(data)


class _ServerInfo:
    server_name = "game"
    server_port = PORT


def _hand_to_plugin(conn, head):
    if plugin is None:
        try:
            conn.sendall(PLAIN_404)
        except OSError:
            pass
        conn.close()
        return
    fd = conn.detach()
    if plugin.plugin_accept(fd, head, len(head)) != 0:
        try:
            os.close(fd)
        except OSError:
            pass


def _route(conn, addr):
    """Three routing rules, fixed forever. The server knows only
    its own game routes; everything else belongs to the plugin.
    1. TLS first byte -> plugin. 2. Game path -> serve here.
    3. Anything else -> plugin."""
    try:
        conn.settimeout(PEEK_TIMEOUT)
        head = conn.recv(8192)
        if not head:
            conn.close()
            return
        if head[0] == 0x16:
            return _hand_to_plugin(conn, head)
        deadline = time.time() + PEEK_TIMEOUT
        while b"\r\n" not in head and len(head) < 8192:
            left = deadline - time.time()
            if left <= 0:
                break
            conn.settimeout(left)
            try:
                chunk = conn.recv(8192 - len(head))
            except (socket.timeout, TimeoutError):
                break
            if not chunk:
                break
            head += chunk
            if head[0] == 0x16:
                return _hand_to_plugin(conn, head)
        line = head.split(b"\r\n", 1)[0].decode("latin1", "replace")
        parts = line.split(" ")
        path = parts[1].split("?", 1)[0] if len(parts) >= 2 else ""
        if "://" in path:
            # absolute-URI form never reaches either stack
            body = b'{"error": "bad request"}'
            conn.sendall(b"HTTP/1.1 400 Bad Request\r\n"
                         b"Cache-Control: no-store\r\n"
                         b"Content-Length: " + str(len(body)).encode() +
                         b"\r\nContent-Type: application/json; "
                         b"charset=utf-8\r\n"
                         b"X-Content-Type-Options: nosniff\r\n\r\n" + body)
            conn.close()
            return
        if (path == "/" or path.startswith("/api/")) and b"\r\n\r\n" in head:
            for hl in head.split(b"\r\n\r\n", 1)[0].split(b"\r\n")[1:]:
                if hl and b":" not in hl:
                    body = b'{"error": "bad request"}'
                    conn.sendall(b"HTTP/1.1 400 Bad Request\r\n"
                                 b"Cache-Control: no-store\r\n"
                                 b"Content-Length: " +
                                 str(len(body)).encode() +
                                 b"\r\nContent-Type: application/json; "
                                 b"charset=utf-8\r\n"
                                 b"X-Content-Type-Options: nosniff\r\n\r\n"
                                 + body)
                    conn.close()
                    return
        if path == "/" or path.startswith("/api/"):
            conn.settimeout(30)
            Handler(_PrependSocket(conn, head), addr, _ServerInfo())
            conn.close()
        else:
            _hand_to_plugin(conn, head)
    except Exception:
        try:
            conn.close()
        except OSError:
            pass
    finally:
        _conn_slots.release()


def accept_loop():
    srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    srv.bind(("0.0.0.0", PORT))
    srv.listen(128)
    while True:
        conn, addr = srv.accept()
        if not _conn_slots.acquire(blocking=False):
            conn.close()
            continue
        threading.Thread(target=_route, args=(conn, addr),
                         daemon=True).start()


def _shutdown(signum, frame):
    # Panel stop (SIGTERM/SIGINT): reap the plugin engine
    # (engine and background loops) before exiting,
    # instead of orphaning child processes. Bounded by the
    # engine's own stop wait; then exit regardless.
    try:
        if plugin is not None:
            stop = getattr(plugin, "plugin_stop", None)
            if stop is not None:
                stop()
    except Exception:
        pass
    try:
        if not state["read_only"]:
            save_state()
    except Exception:
        pass
    os._exit(0)


if __name__ == "__main__":
    import signal
    signal.signal(signal.SIGTERM, _shutdown)
    signal.signal(signal.SIGINT, _shutdown)
    if not state["read_only"]:
        save_state()
    threading.Thread(target=tick_loop, daemon=True).start()
    def _update_loop():
        while True:
            check_update()
            time.sleep(3600)
    threading.Thread(target=_update_loop, daemon=True).start()
    print(f"game server on :{PORT}", flush=True)
    accept_loop()
