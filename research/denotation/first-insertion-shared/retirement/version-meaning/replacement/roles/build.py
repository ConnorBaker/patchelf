"""Build the two-role fallback from the pinned editor and the historical geometry."""
import io
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tarfile

HERE = Path(__file__).resolve().parent
BASE = runpy.run_path(str(HERE.parent / "build.py"))
ROOT, SELECTED, JOINT = (BASE[k] for k in ("ROOT", "SELECTED", "JOINT"))
SDK = BASE["v"]["h"]["SDK"]
ROLES = runpy.run_path(str(JOINT / "roles/build.py"))


def build(work, factored=False):
    with tarfile.open(fileobj=io.BytesIO(subprocess.check_output(
            ["git", "archive", SELECTED, "editor"], cwd=ROOT))) as archive:
        archive.extractall(work, filter="data")
    source = ROLES["materialize"](work)
    if factored:
        subprocess.run(["patch","-s","-p1","-i",HERE/"resource.patch"],cwd=source,check=True)
    editor = work / "editor"
    (editor / "Editor/FirstRunpath.lean").write_bytes((source / "FirstRunpath.lean").read_bytes())
    subprocess.run(["patch", "-s", "-p1", "-i", source / "entry.patch"], cwd=editor, check=True)
    subprocess.run(["lake", "build", "patchelf"], cwd=editor,
                   env=os.environ | {"PATH":str(SDK)+":"+os.environ["PATH"]}, check=True, stdout=sys.stderr)
    return editor / ".lake/build/bin/patchelf"
