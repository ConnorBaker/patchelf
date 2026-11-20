"""Reproduce the provider/shstrtab overlap controls against selected product sources."""
import argparse
import gzip
import hashlib
import os
from pathlib import Path
import struct
import subprocess
import tempfile

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument("--repo", required=True, type=Path, help="built 136f2c8e repository")
parser.add_argument("--lean", type=Path, required=True, help="Lean 4.29.1 executable")
args = parser.parse_args()
repo = args.repo.resolve()
tree = subprocess.check_output(["git", "-C", repo, "rev-parse", "HEAD:lean"], text=True).strip()
if tree != "18775413dd27d6cbd7b61105ac24f62d44ae6fca":
    raise ValueError(f"unexpected Lean source tree {tree}")
sdk = args.lean.resolve()
build = repo / "lean/.lake"
search = [build / "build/lib/lean", build / "packages/Cli/.lake/build/lib/lean"]
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, search)))
fixture = here.parent / "original-occurrence-success/fixtures/operative.elf.gz"
source = gzip.decompress(fixture.read_bytes())
if hashlib.sha256(source).hexdigest() != "7bf3b27d2a055e11924bfaa19464ce1e25d27a96c094db690d151e8463b2e38d":
    raise ValueError("wrong source fixture")
sht, = struct.unpack_from("<I", source, 32)
names, = struct.unpack_from("<H", source, 50)
row = sht + 40 * names
start, size = struct.unpack_from("<II", source, row + 16)
strings = source[start:start + size]
with tempfile.TemporaryDirectory() as temporary:
    cwd = Path(temporary)
    (cwd / "baseline").write_bytes(source)
    cases = {"away": 256, "edge": 420, "one": 421, "four": 424}
    for name, width in cases.items():
        new = bytearray(source)
        new[21504:21504 + size] = strings
        struct.pack_into("<II", new, row + 16, 21504, width)
        (cwd / name).write_bytes(new)
    proc = subprocess.run([sdk, "-DwarningAsError=true", "--run", here / "Probe.lean",
                           "baseline", *cases], cwd=cwd, env=env, capture_output=True, check=True)
    if proc.stdout != (here / "results.txt").read_bytes():
        raise RuntimeError(proc.stdout.decode(errors="replace"))
    print("Five original-source controls matched")
