"""Measure two independently elected predicates on all four combinations."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

args = argparse.ArgumentParser()
for key in ("lean", "check", "scanner", "source", "ordinary", "fallback", "poison", "out"):
    args.add_argument("--" + key, required=True, type=Path)
args.add_argument("--request", required=True)
args.add_argument("--reference", required=True)
opts = args.parse_args()
opts.out.mkdir()
ordinary = opts.ordinary.read_bytes()
poison = opts.poison.read_bytes()
fallback = opts.fallback.read_bytes()
assert len(ordinary) == len(poison) == len(fallback)
changes = [i for i, (before, after) in enumerate(zip(ordinary, poison)) if before != after]
assert len(changes) == 1
pos, = changes
assert fallback[pos] == ordinary[pos] == 4 and poison[pos] == 1
both = opts.out / "wrong-import-and-reference"
both.write_bytes(fallback[:pos] + poison[pos:pos+1] + fallback[pos+1:])
rows = []
for label, file in [("ordinary", opts.ordinary), ("wrong-import", opts.poison),
                    ("fallback", opts.fallback), ("both", both)]:
    run = subprocess.run([opts.lean, "--run", opts.check, opts.source, file, opts.request],
                         text=True, capture_output=True, timeout=600)
    member = opts.reference in subprocess.check_output([opts.scanner, file, opts.reference], text=True).splitlines()
    assert (run.returncode == 0) == (label in ("ordinary", "fallback"))
    if run.returncode:
        assert "retained relocated import binding changed" in run.stderr + run.stdout
    assert member == (label in ("fallback", "both"))
    rows.append(dict(case=label, sha256=hashlib.sha256(file.read_bytes()).hexdigest(),
                     checker=run.returncode, message=(run.stderr or run.stdout).strip(), nix_reference=member))
print(json.dumps(dict(changed_byte=pos, request=opts.request, candidate=opts.reference, outcomes=rows), indent=2))
