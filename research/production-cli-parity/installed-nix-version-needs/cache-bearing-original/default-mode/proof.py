"""Compile the packet against the independently reconstructed f213 research prefix."""
import argparse
import json
import os
from pathlib import Path
import subprocess

p = argparse.ArgumentParser()
p.add_argument("repo", type=Path)
p.add_argument("lean", type=Path)
p.add_argument("prefix", type=Path)
p.add_argument("stage", type=Path)
args = p.parse_args()
args.stage.mkdir(parents=True, exist_ok=False)
sources = Path(__file__).resolve().parent
old = "research/production-cli-parity/path-version-needs/fitting-source-choice/mode-source/public/"
env = {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, [args.stage.resolve(), args.prefix.resolve()]))}
for stem in json.loads((sources / "build.json").read_text()):
    if stem == "BothArgs":
        spec = "f3678458:" + old + "shared-modes/source/ForcedArgs.lean"
    elif stem in {"SameSlot", "SameSlotSource"}:
        spec = "62a78ca5:" + old + "same-mode-608/source/" + stem + ".lean"
    else:
        spec = None
    body = subprocess.check_output(["git", "-C", args.repo, "show", spec]) if spec else (sources / (stem + ".lean")).read_bytes()
    (args.stage / (stem + ".lean")).write_bytes(body)
    subprocess.run([args.lean.resolve(), "-DwarningAsError=true", "-o", stem + ".olean", stem + ".lean"], env=env, cwd=args.stage, check=True)
