#!/usr/bin/env python3
"""Rebind the verified 744d research prefix to the print-reader product."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

ap = argparse.ArgumentParser()
for arg in ["product", "sdk", "baseline", "out"]:
    ap.add_argument("--" + arg, type=lambda x: Path(x).resolve(), required=True)
ap.add_argument("--typed-owner", action="store_true", help="use the corrected typed-owner product")
args = ap.parse_args()
here = Path(__file__).resolve().parent
old = json.loads(gzip.decompress((next(here.parent.glob("foreign-soname/**/native-public/joined-744d/sources.json.gz"))).read_bytes()))
ledger = here / "typed-owner" if args.typed_owner else here
new = json.loads(gzip.decompress((ledger / "sources.json.gz").read_bytes()))
def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def check(path, expected):
    if sha(path) != expected:
        raise ValueError(f"wrong binding: {path}")

args.out.mkdir(exist_ok=False)
src, lib, logs = (args.out / x for x in ("src", "imports", "logs"))
for d in (src, lib, logs):
    d.mkdir()
env = os.environ | {"LEAN_PATH": str(lib)}
lean = args.sdk / "bin/lean"
fresh = []
changed = set()
finished = set()
pending = set(new)
while pending:
    ready = sorted(n for n in pending if set(new[n]["imports"]) <= finished)
    if not ready:
        raise ValueError("cycle in the recorded import graph")
    for n in ready:
        rec = new[n]
        oldrec = old.get(n, {})
        different = (oldrec.get("source") != rec["sha256"] or
                     oldrec.get("imports") != rec["imports"] or
                     oldrec.get("facets") != rec["facets"] or
                     bool(changed.intersection(rec["imports"])))
        if different:
            changed.add(n)
        if rec["owner"] != "research":
            prod = args.product / ".lake/packages/Cli" if rec["owner"] == "Cli" else args.product
            check(prod / (n + ".lean"), rec["sha256"])
            objects = prod / ".lake/build/lib/lean"
        else:
            source = here / "proofs" / (n + ".lean")
            if not source.exists():
                source = args.baseline / "src" / (n + ".lean")
            check(source, rec["sha256"])
            dest = src / (n + ".lean")
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, dest)
            if different:
                artifact = lib / (n + ".olean")
                artifact.parent.mkdir(parents=True, exist_ok=True)
                with (logs / (n.replace("/", ".") + ".txt")).open("wb") as log:
                    subprocess.run([lean, "-j1", "-DwarningAsError=true", "-DmaxHeartbeats=200000",
                                    "-o", artifact, dest], env=env, cwd=src, stdout=log,
                                   stderr=subprocess.STDOUT, check=True)
                fresh.append(n)
                objects = lib
            else:
                objects = args.baseline / "imports"
        for suffix, digest in rec["facets"].items():
            origin = objects / (n + suffix)
            check(origin, digest)
            target = lib / (n + suffix)
            if origin != target:
                target.parent.mkdir(parents=True, exist_ok=True)
                target.symlink_to(origin)
        finished.add(n)
        pending.remove(n)
receipt = {"modules": len(finished), "fresh_research": fresh}
(args.out / "result.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt))
