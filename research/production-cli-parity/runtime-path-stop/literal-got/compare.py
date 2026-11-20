"""Compare the elected OS file byte and DSO observations of ordinary commands."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess

p = argparse.ArgumentParser(description=__doc__)
for key in ["sources", "work", "upstream", "baseline", "candidate"]:
    p.add_argument("--"+key, required=True, type=Path)
a = p.parse_args()
a.work.mkdir()

def watched(data):
    base = struct.unpack_from("<Q", data, 32)[0]
    stride, count = struct.unpack_from("<HH", data, 54)
    entries = [struct.unpack_from("<II6Q", data, base+i*stride) for i in range(count)]
    [row] = [row for row in entries if row[0] == 0x60000042]
    assert row[5] == 1
    return data[row[2]]

report = {}
for name, editor in [("upstream", a.upstream), ("878d", a.baseline), ("d025", a.candidate)]:
    rows = {}
    for src in sorted(a.sources.glob("*.guarded.so")):
        original = src.read_bytes()
        out = a.work / (name+"-"+src.name)
        out.write_bytes(b"untouched")
        run = subprocess.run([editor, "--remove-rpath", "--output", out, src],
                             capture_output=True, text=True)
        assert src.read_bytes() == original and watched(original) == 29
        rec = dict(exit=run.returncode, stderr=run.stderr.strip())
        if run.returncode:
            assert out.read_bytes() == b"untouched"
        else:
            rec["watched"] = watched(out.read_bytes())
            rec["observed"] = list(map(int, subprocess.check_output(
                [a.sources / "observer", out.resolve()], text=True).split()))
        rows[src.name] = rec
    assert len(rows) == 4
    report[name] = dict(binary=hashlib.sha256(editor.read_bytes()).hexdigest(),cases=rows)
print(json.dumps(report, indent=2))
