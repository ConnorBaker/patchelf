"""Measure both native first-code searches in alternating order on the same input files."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

p = argparse.ArgumentParser(description=__doc__)
for key in ("fixtures", "hand", "iterator"):
    p.add_argument("--" + key, type=Path, required=True)
a = p.parse_args()
rows = []
for n in (8192, 16384, 32768, 65536):
    src = a.fixtures / f"in-{n}"
    ns = {"hand": [], "iterator": []}
    for rep in range(9):
        for name in (("hand", "iterator") if rep % 2 == 0 else ("iterator", "hand")):
            found, timings = subprocess.check_output([getattr(a, name), src, "alternate.so"],
                                                    text=True).splitlines()
            assert found == "none"
            ns[name].append(int(timings.split()[-1]))
    rows.append(dict(bytes=n, source=hashlib.sha256(src.read_bytes()).hexdigest(), search_ns=ns))
print(json.dumps(rows, indent=2))
