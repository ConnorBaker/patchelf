"""Run on native AArch64 with GNU as/ld, a ba409658 binary and matching Lean imports."""
import argparse
import hashlib
import json
import struct
import subprocess
from pathlib import Path

p = argparse.ArgumentParser(__doc__)
for name in ("editor", "lean", "out"):
    p.add_argument("--" + name, required=True, type=Path)
a = p.parse_args()
out = a.out.resolve()
out.mkdir(parents=True, exist_ok=False)
here = Path(__file__).resolve().parent

def call(*args):
    return subprocess.run(args, capture_output=True, check=True).stdout

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

src = out / "app.so"
good = out / "good.so"
bad = out / "bad.so"
operand = out / "operand"
raw = b"/p\0other"
operand.write_bytes(raw)
call("as", "-o", out / "app.o", here / "probe.s")
call("ld", "-shared", "--hash-style=both", "-rpath", "/p", out / "app.o", "-o", src)
call(a.editor, "--set-rpath", "@" + str(operand), "--output", good, src)

def selected(b):
    shoff, = struct.unpack_from("<Q", b, 40)
    step, count = struct.unpack_from("<HH", b, 58)
    headers = [struct.unpack_from("<IIQQQQIIQQ", b, shoff + i * step) for i in range(count)]
    dynamic, = [s for s in headers if s[1] == 6]
    pool = headers[dynamic[6]]
    rows = struct.iter_unpack("<QQ", b[dynamic[4]:dynamic[4] + dynamic[5]])
    paths = []
    for tag, index in rows:
        if tag == 0:
            break
        if tag in (15, 29):
            assert tag == 29 and index + len(raw) + 1 <= pool[5]
            paths.append(pool[4] + index)
    slot, = paths
    return slot

data = bytearray(good.read_bytes())
slot = selected(data)
assert data[slot:slot + len(raw) + 1] == raw + b"\0"
data[slot + 3] ^= 1
bad.write_bytes(data)
report = {}
for name, target in (("ordinary", good), ("one_changed_byte", bad)):
    data = target.read_bytes()
    start = selected(data)
    assert call(a.editor, "--print-rpath", target) == b"/p\n"
    assert raw + b"\0" in data
    call(a.lean, "--run", here / "Check.lean", src, operand, target)
    report[name] = {"file_sha256": digest(target), "whole_file_occurrences": data.count(raw + b"\0"),
                    "selected_bytes": data[start:start + len(raw) + 1].hex(),
                    "selected_slot_matches": data[start:start + len(raw) + 1] == raw + b"\0",
                    "visible_and_existing_checker_match": True}
assert report["ordinary"]["selected_slot_matches"] and not report["one_changed_byte"]["selected_slot_matches"]
print(json.dumps({"source": digest(src), "editor": digest(a.editor), "observations": report}, indent=2))
