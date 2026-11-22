"""Reuse the interval-repair proof tier and its identical source, ADD and SET layouts."""
import argparse
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
for arg in ("lean", "prefix", "archive"):
    parser.add_argument(arg, type=Path)
a = parser.parse_args()
lean, prefix, archive = (p.resolve() for p in (a.lean, a.prefix, a.archive))
with tempfile.TemporaryDirectory(prefix="load-fibers-") as stage:
    tmp = Path(stage)
    runpy.run_path(str(here.parent / "interval-repair/replay.py"))["replay"](lean, prefix, archive, tmp)
    env = dict(os.environ, PATH=f"{lean.parent}:{os.environ['PATH']}", LEAN_PATH=f"{tmp}:{prefix}")
    shutil.copyfile(here / "Fibers.lean", tmp / "Fibers.lean")
    for cmd in ([lean, "-DwarningAsError=true", "-o", "Fibers.olean", "Fibers.lean"],
                [lean.parent / "leanchecker", "Fibers"]):
        subprocess.run(cmd, cwd=tmp, env=env, check=True)
    cmd = [lean, "-DwarningAsError=true", "--run", here / "Cases.lean", "original",
           "add-needed", "add-layout", "set-rpath"]
    observed = subprocess.check_output(cmd, cwd=tmp, env=env, text=True)
    print(observed, end="")
    assert observed == (here / "expected.txt").read_text()
