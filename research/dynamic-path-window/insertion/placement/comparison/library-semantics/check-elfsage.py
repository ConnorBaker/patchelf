"""Run a pinned independent symbol reader on the two published RUNPATH fixtures."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile


def check(compiler, checkout, source, target):
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=checkout, text=True).strip()
    assert revision == "5820b10ff6594100f736c4009278188e14e96535"
    assert "b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a" in subprocess.check_output(
        [compiler, "--version"], text=True
    )
    observer = Path(__file__).resolve().with_name("ELFSageObservation.lean")
    with tempfile.TemporaryDirectory() as out:
        env = dict(os.environ, LEAN_PATH=out)
        built = set()

        def compile_module(module):
            if module in built:
                return
            path = Path(*module.split(".")).with_suffix(".lean")
            contents = (checkout / path).read_bytes()
            assert contents == subprocess.check_output(["git", "show", f"HEAD:{path}"], cwd=checkout)
            for dep in re.findall(r"^import (ELFSage\.\S+)", contents.decode(), re.MULTILINE):
                compile_module(dep)
            artifact = (Path(out) / path).with_suffix(".olean")
            artifact.parent.mkdir(parents=True, exist_ok=True)
            subprocess.run([compiler, "-DmaxHeartbeats=200000", "-o", artifact, path],
                           cwd=checkout, env=env, check=True)
            built.add(module)

        compile_module("ELFSage.Types.Symbol")
        for file, digest in [
            (source, "a471922cf522134cbaa8d9d9140889bf4194e93cf02df5d65d99e1145fbb3635"),
            (target, "14ed6d1ce4c33f48ed9c0afe6dfe567b3cbb21ec07835fa9b951132ac3beb24e"),
        ]:
            assert hashlib.sha256(file.read_bytes()).hexdigest() == digest
            for name, status, answer in [
                ("shared", 0, "address=1504 size=4 first4=[188, 255, 255, 23]"),
                ("_DYNAMIC", 1, "uncaught exception: special section, not implemented"),
            ]:
                result = subprocess.run([compiler, "--run", observer, file, name], env=env,
                                        text=True, capture_output=True)
                assert (result.returncode, (result.stdout + result.stderr).strip()) == (status, answer)
                print(file.name, name, answer)
        print(f"{len(built)} independent reader modules compiled")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("lean", "checkout", "source", "target"):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    check(args.lean.resolve(), args.checkout.resolve(), args.source.resolve(), args.target.resolve())
