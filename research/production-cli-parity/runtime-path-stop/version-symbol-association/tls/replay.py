"""Exercise an AArch64 TLS descriptor against both versions in the very same provider."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import struct
import subprocess
import sys

args = argparse.ArgumentParser(description=__doc__)
args.add_argument("editor", type=Path)
args.add_argument("output", type=Path)
args.add_argument("--cc", default="cc")
opt = args.parse_args()
editor, work = opt.editor.resolve(), opt.output.resolve()
here = Path(__file__).resolve().parent
work.mkdir()
for name in ("old", "new"):
    (work / name).mkdir()
def run(*argv):
    return subprocess.run(argv, cwd=work, capture_output=True, text=True, check=True).stdout.strip()
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def guest(name):
    return int(run(sys.executable, "-c", "import ctypes,sys;print(ctypes.CDLL(sys.argv[1]).answer())", work / name))
run(opt.cc, "-shared", "-fPIC", "-nostdlib", f"-Wl,--version-script={here.parent / 'api.map'}",
    "-Wl,-soname,libhiapi.so", here / "provider.c", "-o", "old/libhiapi.so")
shutil.copyfile(work / "old/libhiapi.so", work / "new/libhiapi.so")
run(opt.cc, "-shared", "-fPIC", "-nostdlib", "-Wl,--hash-style=both", "-Wl,--disable-new-dtags",
    "-Wl,-rpath,$ORIGIN/old", "-Lold", here / "client.c", "-lhiapi", "-o", "source.so")
b = bytearray((work / "source.so").read_bytes())
assert b[:6] == b"\x7fELF\x02\x01" and struct.unpack_from("<H", b, 18)[0] == 183
ph = struct.unpack_from("<Q", b, 32)[0]
stride, count = struct.unpack_from("<HH", b, 54)
segments = [struct.unpack_from("<II6Q", b, ph + i * stride) for i in range(count)]
dyn, = [p for p in segments if p[0] == 2]
rows = {}
for pos in range(dyn[2], dyn[2] + dyn[5], 16):
    tag, val = struct.unpack_from("<QQ", b, pos)
    if tag == 0:
        break
    rows[tag] = (pos, val)
def offset(va, n):
    p, = [p for p in segments if p[0] == 1 and p[3] <= va and va + n <= p[3] + p[5]]
    return p[2] + va - p[3]
def name(index):
    start = offset(rows[5][1] + index, 1)
    return b[start:b.index(0, start)].decode()
info = [struct.unpack_from("<Q", b, offset(rows[23][1] + i + 8, 8))[0] for i in range(0, rows[2][1], 24)]
symbol, = [r >> 32 for r in info if r & 0xffffffff == 1031]
sym = offset(rows[6][1] + 24 * symbol, 24)
assert name(struct.unpack_from("<I", b, sym)[0]) == "api" and b[sym + 4] == 0x16
need = offset(rows[0x6ffffffe][1], 16)
_, n, _, aux, _ = struct.unpack_from("<HHIII", b, need)
assert n == 2
pos = need + aux
indexes = {"VERS_1": 15, "VERS_2": 4}
seen = set()
for i in range(n):
    _, _, _, ni, delta = struct.unpack_from("<IHHII", b, pos)
    spelling = name(ni)
    seen.add(spelling)
    struct.pack_into("<H", b, pos + 6, indexes[spelling])
    pos += delta
assert seen == set(indexes)
alias = dyn[3] + rows[15][0] - dyn[2] - 2 * symbol
struct.pack_into("<Q", b, rows[0x6ffffff0][0] + 8, alias)
(work / "overlap.so").write_bytes(b)
out = {"editor": digest(editor), "compiler": run(opt.cc, "--version").splitlines()[0],
       "symbol": symbol, "relocations": run("readelf", "-Wr", "source.so"), "provider": digest(work/"old/libhiapi.so"), "cases": []}
for src in ("source.so", "overlap.so"):
    initial = guest(src)
    assert initial == 35
    for flag in ([], ["--force-rpath"]):
        dest = work / ("force-" if flag else "set-")
        dest = dest.with_name(dest.name + src)
        dest.write_bytes(b"destination marker")
        edit = subprocess.run([editor, *flag, "--set-rpath", "$ORIGIN/new", "--output", dest, work/src],
                              capture_output=True, text=True)
        out["cases"].append({"source":src, "sha256":digest(work/src), "initial":initial, "options":flag,
                             "rc":edit.returncode, "error":edit.stderr.strip(), "destination_untouched":dest.read_bytes()==b"destination marker",
                             "output":digest(dest), "guest":guest(dest) if edit.returncode==0 else None})
print(json.dumps(out, indent=2))
