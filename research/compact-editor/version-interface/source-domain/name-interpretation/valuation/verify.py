"""Cold-rebuild a measured editor and its proof/migration checks on the pinned SDK."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory, TemporaryFile

from compare import base34, base35, declarations, here, prepare

repo = Path(subprocess.check_output(["git", "-C", here, "rev-parse", "--show-toplevel"], text=True).strip())
parser = argparse.ArgumentParser()
parser.add_argument("roots", choices=["34", "35", "full"])
parser.add_argument("--packages", action="store_true", help="also run the two installed AArch64 Nix packages")
args = parser.parse_args()
revision, patch, digest = {
    "34": (base34, "valuation.patch", "2baba515f9b637c37df05ece85e259e83be6cee4d20c5d46bb271bc6d845a44f"),
    "full": (base35, "full.patch", "7913bdc46824e32b41fb4b2d06155e751d4d3b0c41ba1b9c0347f9f46525520b"),
    "35": (base35, "registered.patch", "7913bdc46824e32b41fb4b2d06155e751d4d3b0c41ba1b9c0347f9f46525520b"),
}[args.roots]
with TemporaryDirectory(prefix="patchelf-names-at-") as tmp, TemporaryFile() as archive:
    work = Path(tmp)
    editor = work / "editor"
    subprocess.run(["git", "archive", revision, "editor"], cwd=repo, stdout=archive, check=True)
    archive.seek(0)
    with tarfile.open(fileobj=archive) as tree:
        tree.extractall(work, filter="data")
    batteries = repo / "editor/proofs/.lake/packages/batteries"
    if batteries.exists():
        packages = editor / "proofs/.lake/packages"
        packages.mkdir(parents=True)
        (packages / "batteries").symlink_to(batteries)
    run = subprocess.run
    if args.roots == "full":
        run(["lake", "-d", "proofs", "build"], cwd=editor, check=True)
        def interfaces():
            return subprocess.check_output(["lake", "-d", "proofs", "env", "lean", here / "Interfaces.lean"], cwd=editor)
        before = interfaces()
    if args.packages:
        run(["lake", "build", "patchelf"], cwd=editor, check=True)
        shutil.copy2(editor / ".lake/build/bin/patchelf", work / "stock")
    run(["git", "apply", here / patch], cwd=work, check=True)
    run(["lake", "build", "patchelf", "Editor:shared"], cwd=editor, check=True)
    assert hashlib.sha256((editor / ".lake/build/bin/patchelf").read_bytes()).hexdigest() == digest
    run(["lake", "-d", "proofs", "build"], cwd=editor, check=True)
    lean_path = subprocess.check_output(["lake", "-d", "proofs", "env", "printenv", "LEAN_PATH"], cwd=editor, text=True).strip()
    env = dict(os.environ, LEAN_PATH=f"{work}:{lean_path}")
    prepare(work, repo, revision)
    modules = ["Agreement"] + [f"{mod}Agreement" for mod, *_ in declarations]
    if args.roots != "full":
        modules.append("Resources")
    else:
        after = interfaces()
        assert before == after, (before, after)
        print("Existing public and private source signatures:", after.decode().strip())
    for module in modules:
        run(["lean", "-o", f"{module}.olean", f"{module}.lean"], cwd=work, env=env, check=True)
    (work / "Checked.lean").write_text("".join(f"import {m}\n" for m in modules))
    run(["lean", "-o", "Checked.olean", "Checked.lean"], cwd=work, env=env, check=True)
    run(["leanchecker", "--fresh", "Checked"], cwd=work, env=env, check=True)
    if args.packages:
        run([sys.executable, here / "packages.py", work, work / "stock"], check=True)
        leaf = repo / "research/compact-editor/raw-provider/nix-fixup/multiple/Packages.lean"
        shared = editor / ".lake/build/lib/libelf__editor_Editor.so"
        run(["lean", f"--load-dynlib={shared}", leaf], cwd=work,
            env=dict(env, NIX_FIXUP_CASES=str(work / "manifest")), check=True)
