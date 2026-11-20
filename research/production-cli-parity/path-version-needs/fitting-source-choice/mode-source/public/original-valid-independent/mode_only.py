"""Run on AArch64 with store.so, provider directories and both pinned editors."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

args = argparse.ArgumentParser(description=__doc__)
for name in ("source", "providers", "alternate", "lean_editor", "cpp_editor"):
    args.add_argument(name, type=Path)
a = args.parse_args()
source = bytearray(a.source.read_bytes())
assert hashlib.sha256(source).hexdigest() == "55444970cf04f83865aeec71fbc237ca0879b2bed9b7bbc9108ad47d6de429f3"
request = "$ORIGIN/providers"
assert source[2629:2647] == request.encode() + b":"
source[2646] = 0
with TemporaryDirectory() as tmp:
    d = Path(tmp)
    shutil.copytree(a.providers, d / "providers")
    initial = d / "original.so"
    initial.write_bytes(source)
    def edit(exe, original, target):
        subprocess.run([exe.resolve(), "--force-rpath", "--set-rpath", request,
                        "--output", target, original], check=True)
    def observe(target):
        data = target.read_bytes()
        tags = [struct.unpack_from("<Q", data, pos)[0] for pos in (0x20010, 0x30010)]
        guest = "import ctypes,sys; d=ctypes.CDLL(sys.argv[1]); print(d.answer(),d.second_need())"
        values = subprocess.check_output([sys.executable, "-c", guest, target], text=True,
                    env={**os.environ, "LD_LIBRARY_PATH": str(a.alternate.resolve())}).strip()
        return tags, values
    assert observe(initial) == ([29, 29], "71 99")
    for exe, label, expected in [(a.lean_editor, "lean", ([15,15], "35 99")),
                                 (a.cpp_editor, "upstream", ([15,29], "71 99"))]:
        out = d / (label + ".so")
        edit(exe, initial, out)
        assert observe(out) == expected
        repeated = d / (label + "-repeated.so")
        edit(a.lean_editor, out, repeated)
        assert observe(repeated) == ([15,15], "35 99")
        assert (out.read_bytes() == repeated.read_bytes()) == (label == "lean")
        print(label, expected, "repeated via Lean", observe(repeated))
