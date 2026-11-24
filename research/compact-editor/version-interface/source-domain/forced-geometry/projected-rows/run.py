"""Rebuild one trial from clean tracked inputs and check the positive-source theorem."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess as sp
from tempfile import TemporaryDirectory

from comparison import HERE, REPO, REV, reconstruct


def run(*args, cwd, **kwargs):
    return sp.run(args, cwd=cwd, check=True, **kwargs)


def verify(folder, trial, batteries):
    archive = folder/"editor.tar"
    run("git", "archive", "-o", archive, REV, "editor", cwd=REPO)
    run("tar", "xf", archive, cwd=folder)
    archive.unlink()
    if trial:
        run("git", "apply", HERE/trial, cwd=folder)
    ed = folder/"editor"
    proof = ed/"proofs"
    if batteries:
        target = proof/".lake/packages/batteries"
        target.parent.mkdir(parents=True)
        run("git", "clone", "--no-checkout", "--shared", batteries, target, cwd=folder)
        run("git", "checkout", "--detach", "4af7237d146261353907b06a01b6f3fc06cfa067", cwd=target)
        run("git", "remote", "set-url", "origin", "https://github.com/leanprover-community/batteries", cwd=target)
    run("lake", "build", "patchelf", cwd=ed)
    run(proof/"check", cwd=ed)
    run("lake", "env", "lean", HERE/"TypeDigest.lean", cwd=proof)
    if trial == "rows.patch":
        reconstruct(proof)
        for module in ("SourceBefore", "SourceInclusion", "SourceClients"):
            run("lake", "env", "lean", "-DwarningAsError=true", "-DmaxHeartbeats=200000", "-o",
                proof/f".lake/build/lib/lean/{module}.olean", f"{module}.lean", cwd=proof)
        run("lake", "env", "leanchecker", "--fresh", "SourceClients", cwd=proof)
    run("sha256sum", ed/".lake/build/bin/patchelf", cwd=ed)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trial", choices=["rows.patch", "file-continuation.patch", "baseline"], default="rows.patch")
    parser.add_argument("--batteries", type=Path)
    args = parser.parse_args()
    os.environ.pop("LEAN_PATH", None)
    with TemporaryDirectory(prefix="patchelf-original-rows-") as folder:
        verify(Path(folder), None if args.trial == "baseline" else args.trial, args.batteries)
