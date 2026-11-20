"""Rebuild GNU AArch64 lazy/now DSOs and test the same Lean candidate and loaded PLT provider."""
import argparse
import hashlib
import json
import os
import platform
import struct
import subprocess
import sys
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("--sdk", type=Path, required=True)
p.add_argument("--imports", type=Path, required=True, help="built 51f2eebb project library")
p.add_argument("--out", type=Path, required=True)
a = p.parse_args()
out = a.out.resolve()
out.mkdir(parents=True, exist_ok=False)
before = out / "original"
after = out / "edited"
before.mkdir()
after.mkdir()
here = Path(__file__).resolve().parent
lean = a.sdk.resolve() / "bin/lean"
env = dict(os.environ, LEAN_PATH=str(a.imports.resolve()))
def run(args, **kwargs):
    return subprocess.run(args, cwd=before, check=True, **kwargs)

for name in ("provider", "client"):
    source = subprocess.check_output(["git", "-C", here, "show",
        "7ab302ef:research/production-cli-parity/runtime-path-stop/linker-got/" + name + ".s"])
    (before / (name + ".s")).write_bytes(source)
    run(["aarch64-linux-gnu-as", "-o", name + ".o", name + ".s"])
ld = ["aarch64-linux-gnu-ld", "-shared", "--hash-style=sysv"]
run([*ld, "-soname", "libval.so", "-o", "libval.so", "provider.o"])
for mode in ("lazy", "now"):
    run([*ld, "-z", mode, "-rpath", "$ORIGIN", "-o", mode + ".so", "client.o", "-L.", "-lval"])
run([lean, "-DwarningAsError=true", "-DmaxHeartbeats=200000", here / "Choice.lean"], env=env)
run([lean, "--run", here / "Run.lean", after, before/"lazy.so", before/"now.so"], env=env)
expected = json.loads((here / "anchor.json").read_text())
for case in expected:
    path = (before if case["variant"] == "source" else after) / (case["name"] + ".so")
    data = path.read_bytes()
    assert hashlib.sha256(data).hexdigest() == case["hash"]
    h = struct.unpack_from("<16s2H1I3Q1I6H", data)
    segments = [struct.unpack_from("<IIQQQQQQ", data, h[5]+i*h[9]) for i in range(h[10])]
    dynamic = next(x for x in segments if x[0] == 2)[3]
    symbols = run(["readelf", "-sW", path], text=True, capture_output=True).stdout.splitlines()
    anchor = int(next(l.split()[1] for l in symbols if l.endswith("_GLOBAL_OFFSET_TABLE_")), 16)
    pos = next(x[2]+anchor-x[3] for x in segments if x[0] == 1 and x[3] <= anchor < x[3]+x[5])
    word = struct.unpack_from("<Q", data, pos)[0]
    assert (dynamic, anchor, word) == (case["dynamic"], case["anchor"], case["word"])
    if sys.platform == "linux" and platform.machine() == "aarch64":
        cmd = "import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).stub())"
        child = run([sys.executable, "-c", cmd, path], env=dict(os.environ, LD_LIBRARY_PATH=str(before)),
                    text=True, capture_output=True)
        assert child.stdout.strip() == case["native"]
print("verified four file-root observations")
