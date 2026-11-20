#!/usr/bin/env python3
"""Capture the unchanged packaged portable replay into a fresh directory."""
import argparse
import pathlib
import subprocess
import sys
p = argparse.ArgumentParser()
p.add_argument("--source", required=True)
p.add_argument("--imports", required=True)
p.add_argument("--lake", required=True)
p.add_argument("--mathlib", required=True)
p.add_argument("--out", required=True)
a = p.parse_args()
out = pathlib.Path(a.out).resolve()
out.mkdir(parents=True, exist_ok=False)
replay = pathlib.Path(__file__).resolve().parent.parent / "replay.py"
cmd = [sys.executable, str(replay), "--source", a.source, "--imports", a.imports,
       "--lake", a.lake, "--mathlib", a.mathlib, "--out", str(out / "cases")]
r = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
(out / "stdout.json").write_bytes(r.stdout)
(out / "stderr.log").write_bytes(r.stderr)
(out / "exit.txt").write_text(str(r.returncode) + "\n")
sys.exit(r.returncode)
