"""Run the shared witness on the four native production outcomes from cache_roles.py."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

cli = argparse.ArgumentParser(description=__doc__)
for key in ("lean", "imports", "production", "cases", "out"):
    cli.add_argument("--" + key, required=True, type=Path)
args = cli.parse_args()
cases = args.cases.resolve()
out = args.out.resolve()
out.mkdir(parents=True, exist_ok=False)
release = args.production.resolve() / "lean" / ".lake"
env = {k: os.environ[k] for k in ("PATH", "HOME") if k in os.environ}
env["LEAN_PATH"] = os.pathsep.join(map(str, [
    args.imports.resolve(), release / "build/lib/lean", release / "packages/Cli/.lake/build/lib/lean",
]))
runner = Path(__file__).with_name("WitnessRun.lean").resolve()
receipt = {}
for family in ("unversioned", "versioned"):
    for spelling in ("canonical", "hidden"):
        case = cases / family / spelling
        dest = out / (family + "-" + spelling)
        testenv = env | dict(NEEDED_INPUT="input.elf", NEEDED_OLD="old", NEEDED_NEW="new", NEEDED_OUTPUT=str(dest))
        subprocess.run([args.lean.resolve(), runner], cwd=case, env=testenv, check=True)
        actual = dest.read_bytes()
        assert actual == (case / "actual").read_bytes()
        receipt[family + "/" + spelling] = hashlib.sha256(actual).hexdigest()
(out / "branches.json").write_text(json.dumps(receipt, indent=2) + "\n")
