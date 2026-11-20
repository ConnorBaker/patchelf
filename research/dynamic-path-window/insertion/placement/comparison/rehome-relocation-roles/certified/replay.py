"""Replay recorded normal operations on content-addressed source fixtures."""
import argparse
import hashlib
import json
import os
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["lake", "mathlib", "imports"]:
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("inputs", type=Path, nargs="+", help="input ELF files or directories")
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    cases = json.loads((here / "controls.json").read_text())
    wanted = {case["source"] for case in cases}
    fixtures = {}
    for root in args.inputs:
        for path in root.rglob("*") if root.is_dir() else [root]:
            if path.is_file() and path.stat().st_size < 8_000_000:
                with path.open("rb") as stream:
                    if stream.read(4) != b"\x7fELF":
                        continue
                sha = digest(path.read_bytes())
                if sha in wanted:
                    fixtures[sha] = path.resolve()
    missing = wanted - fixtures.keys()
    if missing:
        parser.error("Missing source ELF SHA-256 " + ", ".join(sorted(missing)))
    cmd = [str(args.lake.resolve()), "env", "lean", "--run",
           str(here / "sources" / "RelocationPlacementMain.lean")]
    env = dict(os.environ, LEAN_PATH=str(args.imports.resolve()))
    with TemporaryDirectory() as tmp:
        for case in cases:
            src = fixtures[case["source"]]
            target = Path(tmp) / case["label"]
            target.write_bytes(b"unchanged on refusal\n")
            req = [case["path"]] if case["mode"] == "rehome" else []
            cp = subprocess.run(cmd + [case["mode"], str(src), *req, str(target)],
                                cwd=args.mathlib, env=env, capture_output=True, text=True)
            actual = ((cp.stderr + cp.stdout).strip(), cp.returncode, digest(target.read_bytes()))
            expected = (case["message"], case["exit"], case["output"])
            if actual != expected or digest(src.read_bytes()) != case["source"]:
                raise RuntimeError(f"{case['label']} {actual!r} expected {expected!r}")
            print(case["label"], cp.returncode, actual[2])


if __name__ == "__main__":
    main()
