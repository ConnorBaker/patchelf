"""Run the proof-carrying command witness and independently run the actual POSIX executable."""
import argparse
import hashlib
import json
import os
import struct
import subprocess
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
for name in ("lean", "production", "imports", "fixture", "output"):
    parser.add_argument("--" + name, type=Path, required=True)
a = parser.parse_args()
lean, prod, imports, fixture, output = (x.resolve() for x in vars(a).values())
output.mkdir(parents=True, exist_ok=False)
product = prod / "lean"
exe = product / ".lake/build/bin/patchelf"
module = Path(__file__).resolve().with_name("WitnessRun.lean")
env = {k: v for k, v in os.environ.items() if k in ("HOME", "PATH", "LANG", "LC_ALL", "TMPDIR")}
libs = [imports, product / ".lake/build/lib/lean", product / ".lake/packages/Cli/.lake/build/lib/lean"]
env["LEAN_PATH"] = os.pathsep.join(map(str, libs))

def sha(data):
    return hashlib.sha256(data).hexdigest()

source = (fixture / "split-consumer").read_bytes()
assert sha(source) == "345d785492630460430b0d23e023ef6c83540c7a02347bd78c0e8cddcbe9bd35"
alpha = b"libalpha.so"
assert source.count(alpha + b"\x00") == 2
raw = b"\xffibalpha.so"
named = bytearray(source)
sht = struct.unpack_from("<Q", source, 40)[0]
lo, hi = sht + 64 * 5, sht + 64 * 26
assert struct.unpack_from("<I", source, lo + 4)[0] == struct.unpack_from("<I", source, hi + 4)[0] == 3
named[hi:hi+4], named[lo:lo+4] = named[lo:lo+4], named[hi:hi+4]
struct.pack_into("<Q", named, hi+32, 157)
cases = [
    ("split", source, alpha, b"alpha.so", True),
    ("invalid-argv", source.replace(alpha+b"\x00", raw+b"\x00"), raw, b"alpha.so", True),
    ("missing-common-index", (fixture/"divergent-consumer").read_bytes(), alpha, b"alpha.so", False),
    ("typed-named-pool", named, alpha, b"2.34", False),
]
report = {}
for name, data, old, new, accepts in cases:
    w = output/name
    w.mkdir()
    (w/"input.elf").write_bytes(data)
    (w/"old").write_bytes(old)
    (w/"new").write_bytes(new)
    sentinel = b"destination sentinel"
    (w/"witness").write_bytes(sentinel)
    if not accepts:
        (w/"actual").write_bytes(sentinel)
    evidence_env = dict(env, NEEDED_INPUT="input.elf", NEEDED_OLD="old", NEEDED_NEW="new", NEEDED_OUTPUT="witness")
    witness = subprocess.run([lean, "-DwarningAsError=true", module], cwd=w, env=evidence_env, capture_output=True)
    actual = subprocess.run([exe, b"--replace-needed", old, new, b"--output", b"actual", b"input.elf"],
                            cwd=w, env=env, capture_output=True)
    target = (w/"actual").read_bytes()
    assert (w/"input.elf").read_bytes() == data
    assert (witness.returncode == 0) == (actual.returncode == 0) == accepts
    assert target == (w/"witness").read_bytes()
    result = dict(source=sha(data), old=old.hex(), new=new.hex(), witness_exit=witness.returncode,
                  public_exit=actual.returncode, public_diagnostic=actual.stderr.decode(errors="replace").strip())
    if accepts:
        native = subprocess.run([w/"actual"], cwd=w, env=dict(env, LD_LIBRARY_PATH=str(fixture/"suffix"), LD_BIND_NOW="1"))
        assert native.returncode == 0
        result.update(output=sha(target),native_exit=native.returncode)
    else:
        assert target == sentinel
        result["preserved_destination"] = True
    report[name] = result
(output/"native.json").write_text(json.dumps(dict(executable=sha(exe.read_bytes()),cases=report),indent=2)+"\n")
print(output/"native.json")
