"""Run with the split store.so, providers, alternate providers and the f676 executable."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

p = argparse.ArgumentParser(description=__doc__)
for k in ("original", "providers", "alternate", "editor"):
    p.add_argument(k, type=Path)
a = p.parse_args()
s = bytearray(a.original.read_bytes())
assert hashlib.sha256(s).hexdigest() == "55444970cf04f83865aeec71fbc237ca0879b2bed9b7bbc9108ad47d6de429f3"
request = "$ORIGIN/providers"
with TemporaryDirectory() as tmp:
    d = Path(tmp)
    shutil.copytree(a.providers, d/"providers")
    s[2646] = 0
    base, converted = d/"base", d/"converted"
    base.write_bytes(s)
    def edit(src, dest):
        subprocess.run([a.editor, "--force-rpath", "--set-rpath", request, "--output", dest, src], check=True)
    def calls(path):
        code = "import ctypes,sys; d=ctypes.CDLL(sys.argv[1]); print(d.answer(),d.second_need())"
        return subprocess.check_output([sys.executable, "-c", code, path], text=True,
            env={**os.environ, "LD_LIBRARY_PATH": str(a.alternate.resolve())}).strip()
    edit(base, converted)
    both = bytearray(converted.read_bytes())
    assert all(struct.unpack_from("<QQ", both, pos) == (15,69) for pos in (0x20010,0x30010))
    second = 0xa00 + 120
    text = request.encode() + bytes(1)
    both[second:second+len(text)] = text
    for index in (120,121):
        struct.pack_into("<Q", both, 0x30018, index)
        src, out = d/str(index), d/(str(index)+".out")
        src.write_bytes(both)
        edit(src, out)
        assert calls(src) == ("35 99" if index == 120 else "71 99")
        assert calls(out) == "35 99"
        assert (src.read_bytes() == out.read_bytes()) == (index == 120)
        final_index = struct.unpack_from("<Q", out.read_bytes(), 0x30018)[0]
        assert final_index == (120 if index == 120 else 69)
        print(index, final_index, calls(src), calls(out))
