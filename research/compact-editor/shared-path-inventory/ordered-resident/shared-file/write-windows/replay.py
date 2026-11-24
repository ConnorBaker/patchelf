"""Build the selected write-window release and replay its previous-domain and package comparisons."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory, TemporaryFile

HERE = Path(__file__).resolve().parent
REPO = Path(subprocess.check_output(["git", "-C", HERE, "rev-parse", "--show-toplevel"], text=True).strip())
ORIGINAL = "23ac8a636906302ebc9ca9542e321f782f502891"
SELECTED = "30327376fe9e0b6a1747dc46091a00b7f33ec884"
SDK = "4.36.0-rc2"
NATIVE = "7913bdc46824e32b41fb4b2d06155e751d4d3b0c41ba1b9c0347f9f46525520b"

def run(*args, **kw):
    return subprocess.run(args, check=True, **kw)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def verify(w, packages):
    assert SDK in subprocess.check_output(["lean", "--version"], text=True)
    with TemporaryFile() as tar:
        run("git", "-C", REPO, "archive", ORIGINAL, "editor", stdout=tar)
        tar.seek(0)
        run("tar", "-x", "-C", w, stdin=tar)
    run("git", "apply", HERE/"windows.patch", cwd=w)
    editor, proofs = w/"editor", w/"editor/proofs"
    lines = subprocess.check_output(["git", "-C", REPO, "ls-tree", "-r", "--name-only", SELECTED, "editor/proofs"], text=True).splitlines()
    for file in lines:
        assert (w/file).read_bytes() == subprocess.check_output(["git", "-C", REPO, "show", SELECTED+":"+file])
    assert not (proofs/"WheelOperands.lean").exists()
    pkg = proofs/".lake/packages/batteries"
    pkg.parent.mkdir(parents=True)
    run("git", "clone", "--quiet", "--shared", REPO/"editor/proofs/.lake/packages/batteries", pkg)
    run("git", "-C", pkg, "checkout", "--detach", "--quiet", "4af7237d146261353907b06a01b6f3fc06cfa067")
    run("lake", "build", "patchelf", cwd=editor)
    native = editor/".lake/build/bin/patchelf"
    assert sha(native) == NATIVE
    run("lake", "build", "Audit", cwd=proofs)
    run("lake", "env", "leanchecker", "--fresh", "Audit", cwd=proofs)
    strict = ["lake", "env", "lean", "-R", ".", "-DwarningAsError=true", "-DmaxHeartbeats=200000"]
    for name in ("Window", "WheelDirectory", "VersionFields", "Named", "ForcedGeometry", "FittingNames", "WheelStage", "Audit"):
        run(*strict, name+".lean", cwd=proofs)
    for name in ("ComparisonModel", "Inclusion", "OlderRemoves", "Coverage", "OlderFitting", "FittingInclusion"):
        shutil.copyfile(HERE/(name+".lean"), proofs/(name+".lean"))
        run(*strict, "-o", ".lake/build/lib/lean/"+name+".olean", name+".lean", cwd=proofs)
    run("lake", "env", "leanchecker", "--fresh", "FittingInclusion", cwd=proofs)
    shutil.copy2(native, w/"selected")
    shutil.copy2(native, w/"trial")
    cases = w/"cases"
    run(sys.executable, "-B", HERE.parents[1]/"original-assignment/cases.py", w)
    shutil.copyfile(cases/"short-actual.so",cases/"short-out.so")
    assert (cases/"grown-actual.so").read_bytes() == (cases/"grown-out.so").read_bytes()
    for name in ("WindowsControls", "BeforeCases", "Growing", "Spans", "Axioms"):
        run(*strict, HERE/(name+".lean"), cwd=proofs, env=os.environ|{"CONTROL_DIR":str(cases)})
    if not packages:
        return
    run(sys.executable, "-B", HERE/"importer.py", REPO, native, proofs)
    compact = REPO/"research/compact-editor"
    run(sys.executable, "-B", compact/"version-interface/source-domain/provider/packages.py", native, proofs)
    installed = compact/"needed-listing/named-path/original-windows"
    run(sys.executable, "-B", installed/"installed.py", w/"nix", native)
    run("lake", "build", "Editor:shared", cwd=editor)
    run(*strict, "--load-dynlib="+str(editor/".lake/build/lib/libelf__editor_Editor.so"),
        installed/"Installed.lean", cwd=proofs, env=os.environ|{"INSTALLED_CASES":str(w/"nix")})
    run(native, "--remove-rpath", "--output", w/"normal.so", w/"nix/zlib")
    program = compact/"shared-path-inventory/no-clobber/path-erasure/source/changed-remove/parsed-file/Predict.lean"
    run(*strict, program, cwd=proofs, env=os.environ|{"REMOVE_ORIGINAL":str(w/"nix/zlib")})
    assert (proofs/"predicted").read_bytes() == (w/"normal.so").read_bytes()

if __name__ == "__main__":
    parse = argparse.ArgumentParser(description=__doc__)
    parse.add_argument("--packages",action="store_true",help="also check installed Nix fixtures and auditwheel 6.8.2")
    with TemporaryDirectory(prefix="patchelf-write-window-replay-") as scratch:
        verify(Path(scratch), parse.parse_args().packages)
