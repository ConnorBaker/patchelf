"""Run on AArch64 Linux. Pass an editor, original provider-selecting APT and its package working directory."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("editor", type=Path)
parser.add_argument("apt", type=Path)
parser.add_argument("packages", type=Path)
parser.add_argument("out", type=Path)
parser.add_argument("--cc", default="cc")
parser.add_argument("--objcopy", default="objcopy")
a = parser.parse_args()
editor, apt, packages, out = (x.resolve() for x in [a.editor, a.apt, a.packages, a.out])
out.mkdir(exist_ok=False)
lib, dbg = out / "libanswer.so", out / "answer.debug"
subprocess.run([a.cc, "-x", "c", "-", "-g", "-fPIC", "-shared", "-Wl,-rpath,/original/lib", "-o", lib],
               input=b"int answer(void){return 42;}\n", check=True)
subprocess.run([a.objcopy, "--only-keep-debug", lib, dbg], check=True)
records = []

def run(args, cwd=None):
    r = subprocess.run(args, cwd=cwd, capture_output=True)
    return [r.returncode, r.stdout.decode(errors="backslashreplace"), r.stderr.decode(errors="backslashreplace")]

def edit(src, args, expected):
    original = src.read_bytes()
    dest = out / ("out-" + str(len(records)))
    dest.write_bytes(b"old destination")
    r = run([editor, *args, "--output", dest, src])
    assert original == src.read_bytes()
    actual = dest.read_bytes()
    if expected is None:
        assert r[0] != 0 and actual == b"old destination", (src, args, r)
    else:
        assert r[0] == 0 and actual == expected and r[1] == "", (src, args, r)
    records.append([src.name, args, r, hashlib.sha256(actual).hexdigest()])

for args in [["--set-rpath", "B"], ["--print-rpath", "--set-rpath", "B"], ["--remove-rpath"],
             ["--print-rpath", "--remove-rpath"], ["--set-os-abi", "linux", "--set-rpath", "B"]]:
    expected = bytearray(dbg.read_bytes())
    if "--set-os-abi" in args:
        expected[7] = 3
    edit(dbg, args, expected)

original = apt.read_bytes()
before = run([apt, "--version"], packages)
assert before[0] == 0 and "9.7.6" in before[1], before
ph, sh = struct.unpack_from("<QQ", original, 32)
ps, pc, ss, sc = struct.unpack_from("<4H", original, 54)
for mask in [1, 3, 7]:
    data = bytearray(original)
    for i in range(pc):
        p = ph + i * ps
        if struct.unpack_from("<I", data, p)[0] == 2:
            struct.pack_into("<Q", data, p + 32, 0)
    for i in range(sc):
        p = sh + i * ss + 4
        kind = struct.unpack_from("<I", data, p)[0]
        if (kind == 6 and mask & 2) or (kind == 11 and mask & 4):
            struct.pack_into("<I", data, p, 8)
    src = out / f"live-{mask}"
    src.write_bytes(data)
    src.chmod(0o755)
    assert run([src, "--version"], packages) == before
    edit(src, ["--set-rpath", "B"], None)
(out / "result.json").write_text(json.dumps(records, indent=2) + "\n")
