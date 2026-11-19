#!/usr/bin/env python3
"""Run the built public Lean operation with paths relative to the caller."""
import json
import os
from pathlib import Path
import sys

if len(sys.argv) != 3:
    sys.exit("usage: remove-rpath INPUT OUTPUT")
root = Path(__file__).resolve().parent
config = json.loads((root / "runner.json").read_text())
args = [config["lake"], "env", "lean", "-DmaxHeartbeats=200000", "--run", config["main"],
        *[str(Path(p).resolve()) for p in sys.argv[1:]]]
env = {k: os.environ[k] for k in ("PATH", "HOME", "TMPDIR", "LANG", "LC_ALL", "ELAN_HOME") if k in os.environ}
env["LEAN_PATH"] = str(root / "imports")
os.chdir(config["mathlib"])
os.execve(args[0], args, env)
