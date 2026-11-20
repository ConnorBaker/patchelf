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
           str(here / "sources" / "RehomeSequenceMain.lean")]
    env = dict(os.environ, LEAN_PATH=str(args.imports.resolve()))
    with TemporaryDirectory() as tmp:
        for case in cases:
            src = fixtures[case["source"]]
            mid, end = (Path(tmp) / (case["case"] + suffix) for suffix in [".set", ".removed"])
            for path in [mid, end]:
                path.write_bytes(b"certified refusals leave existing destinations intact\n")
            cp = subprocess.run(cmd + [str(src), case["text"], str(mid), str(end)],
                                cwd=args.mathlib, env=env, capture_output=True, text=True)
            actual = (cp.returncode, (cp.stderr+cp.stdout).strip(),
                      digest(mid.read_bytes()), digest(end.read_bytes()))
            expected = tuple(case[key] for key in ["exit", "message", "middle", "end"])
            if expected != actual or digest(src.read_bytes()) != case["source"]:
                raise RuntimeError(f"{case['case']} {actual!r} expected {expected!r}")
            print(case["case"], *actual)


if __name__ == "__main__":
    main()
