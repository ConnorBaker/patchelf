"""Compare ordinary editors on a version table with independently backed, identical names."""
from pathlib import Path
import argparse
import hashlib
import os
import shutil
import struct
import subprocess
import sys
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
for arg in ("source", "providers", "alternate", "f8", "candidate", "scanner"):
    parser.add_argument(arg, type=Path)
a = parser.parse_args()
data = bytearray(a.source.read_bytes())
assert hashlib.sha256(data).hexdigest() == "55444970cf04f83865aeec71fbc237ca0879b2bed9b7bbc9108ad47d6de429f3"
sh = struct.unpack_from("<Q", data, 40)[0]
count = struct.unpack_from("<H", data, 60)[0]
assert count == 20 and data[sh+count*64:sh+(count+1)*64] == bytes(64)
pool = bytes(data[0xa00:0xa00+69]) + bytes(87)
assert data[150000:150156] == bytes(156)
data[150000:150156] = pool
struct.pack_into("<H", data, 60, count+1)
struct.pack_into("<IIQQQQIIQQ", data, sh+count*64, 0, 3, 0, 0, 150000, len(pool), 0, 0, 1, 0)
assert struct.unpack_from("<I", data, sh+7*64+40)[0] == 5
struct.pack_into("<I", data, sh+7*64+40, count)
key = "sdfjjsa4m5m5pddbg7qqd7zymszfpnm3-libseccomp-2.6.1-lib"
with tempfile.TemporaryDirectory() as tmp:
    d = Path(tmp)
    shutil.copytree(a.providers, d/"providers")
    source = d/"source.so"
    source.write_bytes(data)
    def observations(path):
        versions = subprocess.check_output(["readelf", "-WV", path], text=True)
        assert all(fragment in versions for fragment in
                   ("Link: 20", "File: libhiapi.so", "Name: VERS_1", "Name: VERS_2"))
        guest = "import ctypes,sys; d=ctypes.CDLL(sys.argv[1]); print(d.answer(),d.second_need())"
        calls = subprocess.check_output([sys.executable, "-c", guest, path], text=True,
                     env={**os.environ, "LD_LIBRARY_PATH": str(a.alternate.resolve())}).strip()
        refs = subprocess.check_output([a.scanner, path, key], text=True).splitlines()
        return calls, refs
    assert observations(source) == ("71 99", [key])
    for exe, flags, calls, refs, digest in [
        (a.f8, ["--force-rpath"], "35 99", [key], "a82f8aa2b03cb3b2d33788297579bdfba3765ec55de1282351da21c868d2b4ac"),
        (a.candidate, ["--force-rpath"], "35 99", [], "b3ee970703cce408e498e5c424c5d489e23808f11ddcfb32aeb92ce6ef494ac2"),
        (a.candidate, [], "71 99", [], "cf03c5ee89ed1d291b0fbbc68b95cbd7ac72934c6c1238e79217a6103297e179"),
    ]:
        out = d/(digest + ".so")
        subprocess.run([exe, *flags, "--set-rpath", "$ORIGIN/providers", "--output", out, source], check=True)
        assert hashlib.sha256(out.read_bytes()).hexdigest() == digest
        assert observations(out) == (calls, refs)
        print(digest, calls, refs)
