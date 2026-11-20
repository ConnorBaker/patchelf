"""Replay interpreter and package-search edits on an independently elected program byte."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("editor", type=Path)
parser.add_argument("cases", type=Path, help="fresh owners.py fixture directory")
parser.add_argument("output", type=Path, help="new output directory")
args = parser.parse_args()
editor = args.editor.resolve()
cases = args.cases.resolve()
out = args.output.resolve()
out.mkdir()
rpath = b"$ORIGIN/relocatable"
loader = b"./" + next(name for name in os.listdir(os.fsencode(cases)) if name.endswith(b"\xff"))

def run(argv):
    return subprocess.run(argv, cwd=cases, capture_output=True, check=True).stdout

def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()

result = {"editor": digest(editor), "cases": {}}
for kind in ("different", "equal", "extend-different"):
    source = cases / (kind + ".src")
    original = digest(source)
    before = run([source]).splitlines()[0]
    path = loader + (b"q" if kind.startswith("extend") else b"")
    changes = [[b"--set-interpreter", path], [b"--set-rpath", rpath]]
    hashes = []
    for order, flags in enumerate([changes, changes[::-1]]):
        dest = out / f"{kind}-{order}"
        run([editor, *flags[0], *flags[1], "--output", dest, source])
        observed, mapped = run([dest]).splitlines()
        assert observed == before and mapped.endswith(b"/" + path[2:])
        assert run([editor, "--print-interpreter", dest]) == path + b"\n"
        assert run([editor, "--print-rpath", dest]) == rpath + b"\n"
        hashes.append(digest(dest))
    assert digest(source) == original
    result["cases"][kind] = {"source": original, "both_orders": hashes, "file_and_memory": before.decode()}
print(json.dumps(result, indent=2))
