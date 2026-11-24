"""Build the common ELF reader and check its old public domains on the selected placement policy."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys
from tempfile import TemporaryDirectory, TemporaryFile

HERE = Path(__file__).resolve().parent
REPO = Path(sp.check_output(["git", "-C", HERE, "rev-parse", "--show-toplevel"], text=True).strip())
OLD = "d68ff953ad8240df4fb50103e8f0876c29529eda"
NEW = "dcf73c108dd5898487b04e2fc040123352aae904"
NATIVE = "291f10ad59bb264f1547c0df057ac55dfcd760dfb35943791dd58d06286b24fa"

def run(*args, **kwargs):
    return sp.run(args, check=True, **kwargs)

def replay(root, packages):
    assert "4.36.0-rc2" in sp.check_output(["lean", "--version"], text=True)
    with TemporaryFile() as tar:
        run("git", "-C", REPO, "archive", OLD, "editor", stdout=tar)
        tar.seek(0)
        run("tar", "-x", "-C", root, stdin=tar)
    patch = HERE/"view.patch"
    assert hashlib.sha256(patch.read_bytes()).hexdigest() == "792ec63f12e90d7fa73cbfb7a98f755479d1290ef4ec26b286c92db6446c8782"
    run("git", "init", "--quiet", root)
    run("git", "apply", patch, cwd=root)
    paths = sp.check_output(["git", "-C", REPO, "ls-tree", "-r", "--name-only", NEW, "editor"], text=True)
    for file in paths.splitlines():
        assert (root/file).read_bytes() == sp.check_output(["git", "-C", REPO, "show", NEW+":"+file]), file
    editor, proof = root/"editor", root/"editor/proofs"
    pkg = proof/".lake/packages/batteries"
    pkg.parent.mkdir(parents=True)
    run("git", "clone", "--shared", "--quiet", REPO/"editor/proofs/.lake/packages/batteries", pkg)
    run("git", "-C", pkg, "checkout", "--quiet", "--detach", "4af7237d146261353907b06a01b6f3fc06cfa067")
    run("lake", "build", "patchelf", cwd=editor)
    native = editor/".lake/build/bin/patchelf"
    assert hashlib.sha256(native.read_bytes()).hexdigest() == NATIVE
    run("lake", "build", "Audit", cwd=proof)
    run("lake", "env", "leanchecker", "--fresh", "Audit", cwd=proof)
    strict = ["lake", "env", "lean", "-R", ".", "-DmaxHeartbeats=200000", "-DwarningAsError=true"]
    for module, artifact in [("SourceReaders","SourceReaders"),("NamedEquality","NamedEquality"),
                             ("WheelEquality","WheelEquality"),("Axioms","ReaderAxioms")]:
        shutil.copyfile(HERE/(module+".lean"), proof/(artifact+".lean"))
        run(*strict, "-o", ".lake/build/lib/lean/"+artifact+".olean", artifact+".lean", cwd=proof)
    run("lake", "env", "leanchecker", "--fresh", "ReaderAxioms", cwd=proof)
    for binary in ("selected", "trial"):
        shutil.copy2(native, root/binary)
    run(sys.executable, "-B", HERE.parents[2]/"original-assignment/cases.py", root)
    if packages:
        run(sys.executable, "-B", HERE.parent/"importer.py", REPO, native, proof)
        program = REPO/"research/compact-editor/version-interface/source-domain/provider/packages.py"
        run(sys.executable, "-B", program, native, proof)
        named = HERE.parent/"named"
        sys.path.insert(0,str(named))
        from packages import make
        inputs = root/"names"
        inputs.mkdir()
        expected = json.loads((named/"receipt.json").read_text())
        assert make(inputs, native, REPO) == expected["packages"]
        result = run(*strict, named/"Check.lean", cwd=proof, env=os.environ|{"PACKAGES":str(inputs)},
                     text=True, capture_output=True)
        assert result.stdout.splitlines() == expected["trial"]

if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--packages", action="store_true", help="also invoke the original auditwheel 6.8.2 and GNU named consumers")
    with TemporaryDirectory(prefix="patchelf-reader-replay-") as tmp:
        replay(Path(tmp), args.parse_args().packages)
