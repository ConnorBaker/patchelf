"""Apply the shared literal/name row realization to the frozen two-role command."""
import difflib
from pathlib import Path
import runpy
import subprocess

HERE = Path(__file__).resolve().parent
roles = runpy.run_path(str(HERE.parents[1] / "first-runpath/joint/roles/build.py"))
source = roles["source"]


def inputs(work):
    src = roles["materialize"](work)
    main = subprocess.check_output(["git", "show", source["release"] + ":editor/Main.lean"], cwd=source["ROOT"]).decode()
    (src / "Main.lean").write_text(main)
    subprocess.run(["patch", "-s", "-p1", "-i", src / "entry.patch"], cwd=src, check=True)
    return src, main


def build(work, demand=True):
    src, main = inputs(work)
    subprocess.run(["patch", "-s", "-p1", "-i", HERE / "request.patch"], cwd=src, check=True)
    if demand:
        subprocess.run(["patch", "-s", "-p1", "-i", HERE / "demand.patch"], cwd=src, check=True)
    (src / "entry.patch").write_text("".join(difflib.unified_diff(main.splitlines(True),
        (src / "Main.lean").read_text().splitlines(True), "a/Main.lean", "b/Main.lean")))
    exe = source["build"](work, src)
    subprocess.run(["patch", "-s", "-p1", "-i", HERE / "flag-proof.patch"], cwd=work/"editor", check=True)
    return exe
