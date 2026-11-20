"""Run with the canonical split store.so, a providers directory, and an ordinary editor."""
import argparse
from hashlib import sha256
from pathlib import Path
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

parser = argparse.ArgumentParser(description=__doc__)
for arg in ("original", "providers", "editor"):
    parser.add_argument(arg, type=Path)
args = parser.parse_args()
original = args.original.read_bytes()
assert sha256(original).hexdigest() == "55444970cf04f83865aeec71fbc237ca0879b2bed9b7bbc9108ad47d6de429f3"
with TemporaryDirectory() as tmp:
    directory = Path(tmp)
    shutil.copytree(args.providers, directory / "providers")
    moved = directory / "moved.so"
    output = directory / "out.so"
    image = bytearray(original)
    image[2661] = 0
    pool = 0xa00
    for cell in (0xfe90, 0x20000, 0x30000):
        assert struct.unpack_from("<QQ", image, cell) == (1, 31)
        struct.pack_into("<Q", image, cell + 8, 120)
    image[pool+120:pool+132] = b"libhiapi.so\0"
    moved.write_bytes(image)
    subprocess.run([args.editor.resolve(), "--force-rpath", "--set-rpath",
                    "$ORIGIN/providers", "--output", output, moved], check=True)
    emitted = output.read_bytes()
    assert emitted[2662:pool+156] == image[2662:pool+156]
    assert sha256(emitted).hexdigest() == "fbad3414b665b555ee5d42d42ded31b6d328f57c7000c3c21fa2cdfbc2163738"
    guest = "import ctypes,sys; d=ctypes.CDLL(sys.argv[1]); print(d.answer(),d.second_need())"
    def observe(path):
        return subprocess.run([sys.executable, "-c", guest, path], capture_output=True, text=True)
    ok = observe(output)
    assert ok.returncode == 0 and ok.stdout.strip() == "35 99", ok
    damaged = directory / "damaged.so"
    changed = bytearray(emitted)
    changed[pool+120] = ord("z")
    damaged.write_bytes(changed)
    bad = observe(damaged)
    assert bad.returncode and "zibhiapi.so: cannot open shared object file" in bad.stderr, bad
    print("35 99; changing the suffix's DT_NEEDED name prevents loading")
