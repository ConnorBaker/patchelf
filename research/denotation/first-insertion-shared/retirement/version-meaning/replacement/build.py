"""Build a selected command whose only first search-path constructor uses callback storage."""
import io
import os
from pathlib import Path
import runpy
import shutil
import sys
import subprocess
import tarfile

HERE = Path(__file__).resolve().parent
v = runpy.run_path(str(HERE.parent / "replay.py"))
ROOT, run = v["ROOT"], v["run"]
JOINT = ROOT / "research/denotation/first-runpath/joint"
SELECTED = "5d147ccf3513c13fc20c78b6f4af2b4c7f166661"


def build(work):
    with tarfile.open(fileobj=io.BytesIO(run("git", "archive", SELECTED, "editor", cwd=ROOT).stdout)) as archive:
        archive.extractall(work, filter="data")
    editor = work / "editor"
    callback = work / "FirstRunpath.lean"
    shutil.copyfile(JOINT / callback.name, callback)
    run("patch", "-s", "-p1", "-i", JOINT / "concision/reader.patch", cwd=work)
    run("patch", "-s", "-p1", "-i", HERE / "roles.patch", cwd=work)
    with (editor / "Editor/Dynamic.lean").open("a") as target:
        target.write("\n" + callback.read_text())
    run("patch", "-s", "-p1", "-i", HERE / "dispatch.patch", cwd=editor)
    env = os.environ | {"PATH":str(v["h"]["SDK"])+":"+os.environ["PATH"]}
    subprocess.run(["lake", "build", "patchelf"], env=env, cwd=editor, check=True, stdout=sys.stderr)
    return editor / ".lake/build/bin/patchelf"
