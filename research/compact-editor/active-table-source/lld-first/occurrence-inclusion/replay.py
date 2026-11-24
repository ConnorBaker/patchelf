"""Authenticate both version readers and check their inclusion with a fresh kernel."""
from pathlib import Path
import io
import os
import shutil
import subprocess
import tarfile
import tempfile

here = Path(__file__).resolve().parent
repo = here.parents[4]
base = "392703b1941fe471ac03553830d08214620cf00a"
versions = Path("editor/Editor/Versions.lean")
inputs = [
    ("six", "version-count/shared-aux.patch", "d061821da0b147a09c8239f1652f7008665c606d"),
    ("occurrence", "occurrences/occurrences.patch", "036ff817b4e3c8f7ba2f39bb2e200a2bb299d090")]


def check(*args, cwd, env=None):
    subprocess.run(args, cwd=cwd, env=env, check=True)


with tempfile.TemporaryDirectory(prefix="patchelf-occurrence-proof-") as tmp:
    stage = Path(tmp)
    archive = subprocess.check_output(["git", "-C", repo, "archive", base, "editor"])
    for label, patch, blob in inputs:
        root = stage / label
        root.mkdir()
        with tarfile.open(fileobj=io.BytesIO(archive)) as tree:
            tree.extractall(root, filter="data")
        check("git", "apply", here.parent / patch, cwd=root)
        assert subprocess.check_output(["git", "hash-object", versions], cwd=root, text=True).strip() == blob
        check("lake", "build", "+Editor.Versions", cwd=root / "editor")
        path = subprocess.check_output(["lake","env","printenv","LEAN_PATH"], cwd=root / "editor", text=True).strip()
        env = os.environ | {"LEAN_PATH": str(root) + ":" + path}
        if label == "six":
            original = (root / versions).read_text()
        source = original.replace("namespace Editor.Versions","open Editor\nnamespace Former")
        source = source.replace("end Editor.Versions","end Former")
        (root / "Former.lean").write_text(source)
        check("lean", "-DwarningAsError=true", "-o", "Former.olean", "Former.lean", cwd=root, env=env)
        if label == "six":
            module = "Original"
            (root / "Original.lean").write_text("""import Former
import Editor.Versions
theorem exactLayout : @Former.layout = @Editor.Versions.layout := rfl
theorem exactQuery : @Former.wordQuery = @Editor.Versions.wordQuery := rfl
#print axioms exactQuery
""")
        else:
            module = "Inclusion"
            shutil.copyfile(here / "Inclusion.lean", root / "Inclusion.lean")
        check("lean", "-DwarningAsError=true", "-o", module + ".olean", module + ".lean", cwd=root, env=env)
        check("leanchecker", "--fresh", module, cwd=root, env=env)
        print(f"{module} verified against Versions.lean {blob}", flush=True)
