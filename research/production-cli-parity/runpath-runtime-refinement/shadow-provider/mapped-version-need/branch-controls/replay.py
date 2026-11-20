"""Rebuild the ordinary i386 consumer and compare the pure editor with the public CLI."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
for flag in ("cross-prefix", "qemu", "lean", "project", "operative", "providers", "work"):
    parser.add_argument("--" + flag, required=True, type=Path)
a = parser.parse_args()
here = Path(__file__).resolve().parent
work = a.work.resolve()
work.mkdir(exist_ok=False)
stages = work / "stages"
stages.mkdir()
r = a.project.resolve()
cli = r / ".lake/build/bin/patchelf"
prefix = a.cross_prefix.resolve() / "usr"
providers = a.providers.resolve()
tool_env = dict(os.environ, LD_LIBRARY_PATH=str(prefix / "lib/aarch64-linux-gnu"))
lean_env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (r / ".lake/build/lib/lean", r / ".lake/packages/Cli/.lake/build/lib/lean"))))

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def run(cmd, **kwargs):
    return subprocess.run(cmd, check=True, capture_output=True, **kwargs).stdout

ordinary = work / "ordinary"
run([prefix / "bin/i686-linux-gnu-as", "-o", work / "start.o", here / "start.s"], env=tool_env)
run([prefix / "bin/i686-linux-gnu-ld", "-o", ordinary, "-m", "elf_i386", "-dynamic-linker",
     "/lib/ld-linux.so.2", "-rpath", "other.so", work / "start.o", "-L" + str(providers), "-lchoice"], env=tool_env)
operative = work / "operative"
shutil.copy2(a.operative, operative)
assert sha(operative) == "7bf3b27d2a055e11924bfaa19464ce1e25d27a96c094db690d151e8463b2e38d"
zero = work / "zero"
data = bytearray(operative.read_bytes())
assert struct.unpack_from("<II", data, 28620) == (0x6fffffff, 1)
struct.pack_into("<I", data, 28624, 0)
zero.write_bytes(data)
zero.chmod(0o755)
inputs = [operative, zero, ordinary]
def probe(module, args, expected):
    raw = run([a.lean, "--run", here / module, *args], env=lean_env)
    (work / expected).write_bytes(raw)
    assert raw == (here / expected).read_bytes(), expected

probe("Trace.lean", [stages, *inputs], "stages.txt")
probe("Sources.lean", inputs, "source-resources.txt")
probe("Versions.lean", [*inputs, *(stages / (f.name + "-actual") for f in inputs)], "version-reads.txt")
authority = json.loads((here / "797e1886.json").read_text())["files"]
for file in inputs:
    expected = authority[file.name]
    assert sha(file) == expected["source"]
    out = work / (file.name + ".elf")
    run([cli, "--replace-needed", "libchoice.so", "other.so", "--output", out, file])
    assert sha(file) == expected["source"] and sha(out) == expected["output_or_sentinel"]
    assert out.read_bytes() == (stages / (file.name + "-actual")).read_bytes()
    for stage in sorted(stages.glob(file.name + "-*")):
        assert sha(stage) == expected[stage.name[len(file.name)+1:]]
    for f, lib, code in [(file, b"libchoice.so\n", 35), (out, b"other.so\n", 88)]:
        assert run([cli, "--print-needed", f]) == lib
        guest = subprocess.run([a.qemu, "-L", prefix / "i686-linux-gnu", "-U", "LD_PRELOAD",
                                "-E", "LD_LIBRARY_PATH=" + str(providers), f], capture_output=True)
        assert (guest.returncode, guest.stderr) == (code, b""), (f, guest.returncode, guest.stderr)
print("Three public edits match the pure branch outputs, all three source and target guest pairs passed.")
