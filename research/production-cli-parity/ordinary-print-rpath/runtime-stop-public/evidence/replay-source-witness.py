"""Run the compiled source qualifier and check each registered source classification."""
import argparse
import csv
import hashlib
import subprocess
import tempfile
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("lean", type=Path)
parser.add_argument("cases", type=Path, help="Four tab-separated fields: case, expected, SHA-256, source path")
parser.add_argument("output", type=Path)
args = parser.parse_args()
with args.cases.open() as stream:
    cases = list(csv.reader(stream, delimiter="\t"))
sources = [Path(source).resolve() for _, _, _, source in cases]
for (name, _, digest, _), source in zip(cases, sources, strict=True):
    if hashlib.sha256(source.read_bytes()).hexdigest() != digest:
        raise SystemExit(f"{name}: original SHA-256 mismatch")
with tempfile.TemporaryDirectory() as temporary:
    driver = Path(temporary) / "Driver.lean"
    driver.write_text("import StopQualifiedMain\n")
    proc = subprocess.run([args.lean.resolve(), "--run", driver, *sources],
                          check=True, capture_output=True, text=True)
args.output.write_text(proc.stdout)
rows = list(csv.reader(proc.stdout.splitlines(), delimiter="\t"))
for (name, expected, _, _), source, row in zip(cases, sources, rows, strict=True):
    if row[:2] != [str(source), expected]:
        raise SystemExit(f"{name}: expected {expected}, observed {row}")
print(f"Verified {len(rows)} original source classifications.")
