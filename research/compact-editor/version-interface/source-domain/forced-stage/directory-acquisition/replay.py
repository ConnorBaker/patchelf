"""Run with the released Lean toolchain on PATH, GNU cc, sha256sum, and Python pyelftools."""
import argparse
import hashlib
import os
import shutil
import subprocess as sp
import tempfile
from pathlib import Path
from packages import cases

HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p / "editor/proofs/WheelFile.lean").exists())
REV = "78b0b97facd9d0bc983b895e70ba3f2650751417"

def run(*args, cwd, env=None):
    sp.run(args, cwd=cwd, env=env, check=True)

def archived(p):
    archive = p / "editor.tar"
    with archive.open("wb") as stream:
        sp.run(["git", "-C", ROOT, "archive", REV, "editor"], stdout=stream, check=True)
    run("tar", "-xf", archive, cwd=p)
    archive.unlink()
    return p / "editor"

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--shipped", type=Path, help="verified release binary, instead of building it")
    parser.add_argument("--batteries", type=Path, help="pinned clean dependency checkout, for offline replay")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="wheel-query-") as temp:
        work = Path(temp)
        base = archived(work)
        shipped = args.shipped.resolve() if args.shipped else base / ".lake/build/bin/patchelf"
        if not args.shipped:
            run("lake", "build", "patchelf", cwd=base)
        assert hashlib.sha256(shipped.read_bytes()).hexdigest() == "c0cd89c792a3bcf487f6bdab3e6fd0c58be0b665003da4a8d60d67095d7d604a"
        trial = work / "trial"
        trial.mkdir()
        editor = archived(trial)
        run("git", "apply", HERE / "candidate.patch", cwd=trial)
        for tree in (base, editor):
            run("python3", HERE / "inventory.py", tree, cwd=work)
        proofs = editor / "proofs"
        run("lake", "build", "patchelf", cwd=editor)
        if args.batteries:
            depot = args.batteries.resolve()
            assert sp.check_output(["git", "rev-parse", "HEAD"], cwd=depot).strip() == b"4af7237d146261353907b06a01b6f3fc06cfa067"
            run("git", "diff", "--quiet", "HEAD", "--", cwd=depot)
            target = proofs / ".lake/packages/batteries"
            shutil.copytree(depot, target, ignore=shutil.ignore_patterns(".lake"))
        run("lake", "build", "Audit", cwd=proofs)
        run("lake", "env", "leanchecker", "--fresh", "Audit", cwd=proofs)
        # Re-elaborate and kernel-check the external all-input comparison on the same bound imports.
        shutil.copyfile(HERE / "Scope.lean", proofs / "Scope.lean")
        run("lake", "env", "lean", "-DwarningAsError=true", "-o", "Scope.olean", "Scope.lean", cwd=proofs)
        run("lake", "env", "bash", "-c", 'export LEAN_PATH="$PWD:$LEAN_PATH"; exec leanchecker --fresh Scope', cwd=proofs)
        inputs = work / "cases"
        cases(ROOT, inputs, shipped, editor / ".lake/build/bin/patchelf")
        env = dict(os.environ, CASES_DIR=str(inputs))
        run("lake", "env", "lean", HERE / "HeaderLicenses.lean", cwd=proofs, env=env)
        probe = (HERE.parent / "Probe.lean").read_text()
        # Reuse the exact comparison with both native midpoints and both reconstructive refusals.
        consumer = proofs / "Packages.lean"
        consumer.write_text(probe +
            '#eval show IO Unit from do\n  let root := (← IO.getEnv "CASES_DIR").get!\n'
            '  for d in ["single-fresh","default-fresh","single-resident","default-resident"] do\n'
            '    checkWheel (root ++ "/" ++ d)\n')
        run("lake", "env", "lean", consumer, cwd=proofs, env=env)

if __name__ == "__main__":
    main()
