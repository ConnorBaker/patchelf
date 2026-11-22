"""Replay against the original trial BootstrapPrefix closure and the two authenticated ELF images."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

p = argparse.ArgumentParser(description=__doc__)
for key in ["sdk_bin", "trial_lib", "source", "proposal"]:
    p.add_argument(key, type=lambda x: Path(x).resolve())
args = p.parse_args()
here = Path(__file__).resolve().parent
bindings = json.loads(gzip.decompress((here / "bindings.json.gz").read_bytes()))


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_hash(path, expected):
    if digest(path) != expected:
        raise ValueError(f"unexpected SHA-256 of {path}")


check_hash(args.source, "d02c7044b0f4dcce785c322bbae68bb648d704803225d3cb67ab9b951d99c976")
check_hash(args.proposal, "22ba8c49116a417c0d5a0f1380817828ba29680a9f4e2f48c7d71ac395cb20ac")
with tempfile.TemporaryDirectory(prefix="load-residue-replay-") as tmp:
    w = Path(tmp)
    env = dict(os.environ, LEAN_PATH=str(w), PATH=f"{args.sdk_bin}:{os.environ['PATH']}")
    for name, row in bindings.items():
        module = Path(*name.split("."))
        for facet, expected in row["files"].items():
            rel = module.with_suffix("." + facet)
            check_hash(args.trial_lib / rel, expected)
            (w / rel).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(args.trial_lib / rel, w / rel)
    for f in ["ResiduePlacement.lean", "Audit.lean"]:
        shutil.copyfile(here / f, w / f)

    def run(*cmd):
        return subprocess.run(cmd, cwd=w, env=env, check=True, text=True, capture_output=True).stdout.strip()

    if "4.29.1" not in run("lean", "--version"):
        raise ValueError("Lean 4.29.1 required")
    run("lean", "-DwarningAsError=true", "-o", "ResiduePlacement.olean", "ResiduePlacement.lean")
    run("leanchecker", "--fresh", "ResiduePlacement")
    print(run("lean", "-DwarningAsError=true", "Audit.lean"))
    print(run("lean", "--run", "ResiduePlacement.lean", args.source, args.proposal, "result"))
    check_hash(w / "result", "2a4de6ae358120d998bcd6a337ef2f367508135b9bac804030da7703b94be22d")
    print(digest(w / "result"))
