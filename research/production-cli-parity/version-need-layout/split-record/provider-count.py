"""Vary only DT_VERNEEDNUM before a combined RUNPATH/provider substitution."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys

parser = argparse.ArgumentParser(description=__doc__)
for arg in ("base", "providers", "editor", "output"):
    parser.add_argument(arg, type=Path)
a = parser.parse_args()
d = a.output.resolve()
d.mkdir()
(d / "old").symlink_to(a.providers.resolve() / "old", target_is_directory=True)
(d / "new").mkdir()
(d / "new/libnextx.so").symlink_to(a.providers.resolve() / "new/libhiapi.so")
orig = (a.base / "consumer.so").read_bytes()
ph, = struct.unpack_from("<Q", orig, 32)
pw, pn = struct.unpack_from("<HH", orig, 54)
headers = [struct.unpack_from("<II6Q", orig, ph + i * pw) for i in range(pn)]
dyn, = [h for h in headers if h[0] == 2]
word, = [p + 8 for p in range(dyn[2], dyn[2] + dyn[5], 16) if struct.unpack_from("<Q", orig, p)[0] == 0x6fffffff]
assert struct.unpack_from("<Q", orig, word)[0] == 1

def observe(file):
    test = "import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).answer())"
    r = subprocess.run([sys.executable, "-c", test, file], capture_output=True, text=True)
    return [r.returncode, r.stdout.strip(), r.stderr.strip().replace(str(d), "<DIR>")]

rows = []
for count in (1, 0):
    b = bytearray(orig)
    struct.pack_into("<Q", b, word, count)
    src = d / f"count-{count}.so"
    src.write_bytes(b)
    dst = d / f"result-{count}.so"
    dst.write_bytes(b"unchanged")
    result = subprocess.run([a.editor, "--set-rpath", "$ORIGIN/new", "--replace-needed", "libhiapi.so", "libnextx.so",
                             "--output", dst, src], capture_output=True, text=True)
    rows.append(dict(count=count, original=observe(src), cmd=result.returncode, error=result.stderr.strip(),
                     retained_destination=dst.read_bytes() == b"unchanged",
                     target=observe(dst) if result.returncode == 0 else None))
print(json.dumps(rows, indent=2))
