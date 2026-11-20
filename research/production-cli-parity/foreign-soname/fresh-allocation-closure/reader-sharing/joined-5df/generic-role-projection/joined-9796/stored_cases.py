"""Recreate the ten stored SONAME command outputs for the joined proof driver."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
for name in ("arm", "s390x", "editor", "out"):
    parser.add_argument("--" + name, required=True, type=lambda p: Path(p).resolve())
args = parser.parse_args()
study = Path(__file__).resolve().parents[5] / "stored-source-law"
records = json.loads((study / "controls.json").read_text())
sha = lambda data: hashlib.sha256(data).hexdigest()
assert sha(args.editor.read_bytes()) == "28cb0ca5fd6a68f67b38cd331443615b4d7b774a1bdf6afa513061404d9a5fb4"
args.out.mkdir()
rows = []
for label, case in records.items():
    data = bytearray(getattr(args, case["base"]).read_bytes()[:case["length"]])
    data.extend(bytes(case["length"] - len(data)))
    for offset, value in case["changes"]:
        patch = bytes.fromhex(value)
        data[offset:offset + len(patch)] = patch
    assert sha(data) == case["source"]
    src, dst = args.out / (label + " source.so"), args.out / (label + " output.so")
    src.write_bytes(data)
    subprocess.run([args.editor, "--set-soname", case["request"], "--output", dst, src], check=True)
    assert sha(src.read_bytes()) == case["source"] and sha(dst.read_bytes()) == case["output"], label
    rows.append("\t".join(map(str, (label, src, case["extent"], case["request"], dst))))
(args.out / "cases.tsv").write_text("\n".join(rows) + "\n")
