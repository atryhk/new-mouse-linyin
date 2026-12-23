#!/usr/bin/env python3
"""Build the two-file deployment: dist/app.py + dist/libgame.so.
Compiles the plugin, hashes it, signs the manifest (Ed25519) and
injects it into the launcher copy. Signing seed comes from
LINYING_SIGN_SEED_HEX; without it an ephemeral key is generated and
the build is marked as such (fine for local tests, not for release:
the public key changes every build)."""
import hashlib
import json
import os
import re
import shutil
import struct
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))

VERSION = int(os.environ.get("PLUGIN_VERSION", "1"))


# ---- Ed25519 signing (merged) ----
_q = 2**255 - 19
_l = 2**252 + 27742317777372353535851937790883648493
_d = -121665 * pow(121666, _q - 2, _q) % _q
_I = pow(2, (_q - 1) // 4, _q)


def _xrecover(y):
    xx = (y * y - 1) * pow(_d * y * y + 1, _q - 2, _q)
    x = pow(xx, (_q + 3) // 8, _q)
    if (x * x - xx) % _q != 0:
        x = (x * _I) % _q
    if x % 2 != 0:
        x = _q - x
    return x


_By = 4 * pow(5, _q - 2, _q) % _q
_B = (_xrecover(_By), _By)


def _edwards(P, Q):
    x1, y1 = P
    x2, y2 = Q
    denom = pow(1 + _d * x1 * x2 * y1 * y2, _q - 2, _q)
    x3 = (x1 * y2 + x2 * y1) * denom % _q
    denom = pow(1 - _d * x1 * x2 * y1 * y2, _q - 2, _q)
    y3 = (y1 * y2 + x1 * x2) * denom % _q
    return x3, y3


def _scalarmult(P, e):
    if e == 0:
        return 0, 1
    Q = _scalarmult(P, e // 2)
    Q = _edwards(Q, Q)
    if e & 1:
        Q = _edwards(Q, P)
    return Q


def _encodeint(y):
    return y.to_bytes(32, "little")


def _encodepoint(P):
    x, y = P
    bits = [(y >> i) & 1 for i in range(255)] + [x & 1]
    return bytes(sum(bits[i * 8 + j] << j for j in range(8))
                 for i in range(32))


def _decodeint(s):
    return int.from_bytes(s, "little")


def _decodepoint(s):
    y = _decodeint(s) & (2**255 - 1)
    x = _xrecover(y)
    if x & 1 != (s[31] >> 7):
        x = _q - x
    return x, y


def _hint(m):
    return int.from_bytes(hashlib.sha512(m).digest(), "little")


def ed_publickey(seed):
    h = hashlib.sha512(seed).digest()
    a = 2**254 + sum(2**i * ((h[i // 8] >> (i % 8)) & 1)
                     for i in range(3, 254))
    return _encodepoint(_scalarmult(_B, a))


def ed_sign(seed, msg):
    h = hashlib.sha512(seed).digest()
    a = 2**254 + sum(2**i * ((h[i // 8] >> (i % 8)) & 1)
                     for i in range(3, 254))
    pk = _encodepoint(_scalarmult(_B, a))
    r = _hint(h[32:] + msg) % _l
    R = _scalarmult(_B, r)
    S = (r + _hint(_encodepoint(R) + pk + msg) * a) % _l
    return _encodepoint(R) + _encodeint(S)


def verify(pk, msg, sig):
    if len(sig) != 64 or len(pk) != 32:
        return False
    try:
        R = _decodepoint(sig[:32])
        A = _decodepoint(pk)
    except Exception:
        return False
    S = _decodeint(sig[32:])
    if S >= _l:
        return False
    h = _hint(sig[:32] + pk + msg) % _l
    return _scalarmult(_B, S) == _edwards(R, _scalarmult(A, h))



def zero_comment(path):
    """Zero the .comment section in place. True only when the
    section table parsed and .comment is absent or zeroed and
    no .symtab remains; False on any structural surprise."""
    with open(path, "rb") as fh:
        data = bytearray(fh.read())
    if data[:4] != b"\x7fELF" or data[4] != 2 or data[5] != 1:
        return False
    e_shoff = struct.unpack_from("<Q", data, 0x28)[0]
    e_shentsize, e_shnum, e_shstrndx = struct.unpack_from(
        "<HHH", data, 0x3A)
    if not e_shoff and not e_shnum:
        return True
    if e_shentsize < 64 or not e_shnum or e_shstrndx >= e_shnum:
        return False
    if e_shoff + e_shnum * e_shentsize > len(data):
        return False

    def sh(i):
        off = e_shoff + i * e_shentsize
        name, typ = struct.unpack_from("<II", data, off)
        addr, offset, size = struct.unpack_from("<QQQ", data,
                                               off + 0x10)
        return name, typ, offset, size

    _, _, str_off, str_size = sh(e_shstrndx)
    if str_off + str_size > len(data):
        return False
    for i in range(e_shnum):
        name, typ, offset, size = sh(i)
        if name >= str_size:
            return False
        end = data.find(b"\0", str_off + name, str_off + str_size)
        if end < 0:
            return False
        if data[str_off + name:end] == b".symtab":
            return False
        if data[str_off + name:end] == b".comment":
            if offset + size > len(data):
                return False
            data[offset:offset + size] = b"\0" * size
    with open(path, "wb") as fh:
        fh.write(data)
    return True


def main():
    dist = ROOT / os.environ.get("DIST_DIR", "dist")
    dist.mkdir(exist_ok=True)
    go = shutil.which("go") or str(
        Path.home() / "workspace" / ".gotool" / "bin" / "go")
    tmp = ROOT / ".build-tmp"
    tmp.mkdir(exist_ok=True)
    env = dict(os.environ, CGO_ENABLED="1",
               TMPDIR=str(tmp), GOTMPDIR=str(tmp),
               PATH=str(Path(go).parent) + ":" + os.environ.get("PATH", ""))
    garble = shutil.which("garble") or str(
        Path.home() / "go" / "bin" / "garble")
    # Fail closed: a plain `go build` fallback silently shipped
    # an unobfuscated plugin when garble was missing (CI installs
    # it, so a miss means the toolchain is broken, not optional).
    if not Path(garble).exists():
        sys.exit("garble not found; refusing to build unobfuscated")
    builder = [garble, "-tiny", "build"]
    subprocess.run(builder + ["-buildmode=c-shared", "-trimpath",
                    "-tags", "with_utls with_quic",
                    "-ldflags=-s -w -extldflags=-Wl,--version-script=" + str(ROOT / "plugin-go" / "exports.map"), "-o", str(dist / "libgame.so"),
                    "."], cwd=ROOT / "plugin-go",
                   check=True, env=env)
    # Fail closed: an unstripped plugin carries symbol/comment
    # surface the build exists to remove; a strip failure is a
    # broken build, not a warning. The host GNU strip cannot
    # strip a foreign-arch plugin (the arm64 build silently
    # shipped unstripped while this was check=False), so pick
    # a cross-capable tool for foreign GOARCH: llvm-strip, else
    # zig objcopy (CI installs zig for the arm64 CC anyway).
    target = str(dist / "libgame.so")
    goarch = os.environ.get("GOARCH", "")
    host_arch = {"x86_64": "amd64", "aarch64": "arm64"}.get(
        os.uname().machine, "")
    if goarch and host_arch and goarch != host_arch:
        if shutil.which("llvm-strip"):
            subprocess.run(["llvm-strip", "--strip-all", "-R",
                            ".comment", target], check=True)
        elif shutil.which("zig"):
            # zig objcopy has no remove-section flag; strip to
            # a sibling, move over, then zero .comment in place
            # (simple's strip_any discipline), verifying the
            # section table instead of trusting the tool.
            subprocess.run(["zig", "objcopy", "--strip-all",
                            target, target + ".s"], check=True)
            shutil.move(target + ".s", target)
            if not zero_comment(target):
                sys.exit(".comment could not be verified zeroed; "
                         "refusing unstripped plugin")
        else:
            sys.exit("no cross strip tool (llvm-strip/zig) for "
                     + goarch + "; refusing unstripped plugin")
    else:
        subprocess.run(["strip", "--strip-all", "-R", ".comment",
                        target], check=True)
    header = dist / "libgame.h"
    if header.exists():
        header.unlink()  # deployment is two files, no header
    digest = hashlib.sha256((dist / "libgame.so").read_bytes()).hexdigest()

    seed_hex = os.environ.get("LINYING_SIGN_SEED_HEX", "")
    ephemeral = not seed_hex
    seed = bytes.fromhex(seed_hex) if seed_hex else os.urandom(32)
    manifest = {"name": "game", "file": "libgame.so",
                "version": VERSION, "abi": 2, "sha256": digest}
    core = json.dumps(manifest, sort_keys=True,
                      separators=(",", ":")).encode()
    manifest["pubkey"] = ed_publickey(seed).hex()
    manifest["signature"] = ed_sign(seed, core).hex()

    src = (ROOT / "app.py").read_text()
    injected, n = re.subn(r"^PLUGIN_MANIFEST = .*# build-injected$",
                          "PLUGIN_MANIFEST = " + json.dumps(manifest) +
                          "  # build-injected", src, flags=re.M)
    assert n == 1, "manifest placeholder not found"
    (dist / "app.py").write_text(injected)
    print(f"dist: app.py {len(injected)}B libgame.so "
          f"{(dist / 'libgame.so').stat().st_size}B sha256={digest[:16]}… "
          f"version={VERSION} ephemeral_key={ephemeral}")


if __name__ == "__main__":
    main()
