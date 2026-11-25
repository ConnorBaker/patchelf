"""Construct both path tags from one frozen joint writer."""
from pathlib import Path
import runpy
import subprocess

HERE = Path(__file__).resolve().parent
joint = runpy.run_path(str(HERE.parent / "package/check.py"))
source = joint["source"]
pin = "095114b55914252b94e67d0315699121fea144cd"


def materialize(work):
    frozen = work / "sources"
    frozen.mkdir()
    for name in ("FirstRunpath.lean", "entry.patch"):
        path = (HERE.parent / name).relative_to(source["ROOT"])
        (frozen / name).write_bytes(subprocess.check_output(["git", "show", f"{pin}:{path}"], cwd=source["ROOT"]))
    subprocess.run(["patch", "-s", "-p1", "-i", HERE / "roles.patch"], cwd=frozen, check=True)
    return frozen


def build(work):
    return source["build"](work, materialize(work))
