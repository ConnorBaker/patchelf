"""Reissue the source-qualified set/remove and reopen actual outputs under the selected alternative."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess
from tempfile import TemporaryDirectory


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ["lake", "mathlib", "imports", "original"]:
        parser.add_argument("--" + arg, type=Path, required=True)
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    env = dict(os.environ, LEAN_PATH=str(args.imports.resolve()))
    cli = here.parents[1] / "sequence/sources/RehomeSequenceMain.lean"
    removal = here.parents[1] / "certified/sources/RelocationPlacementMain.lean"
    fixtures = runpy.run_path(str(here.parent / "fixtures.py"))
    cases = json.loads((here / "controls.json").read_text())
    with TemporaryDirectory() as tmp:
        dest = Path(tmp)
        fixtures["emit"](args.original.read_bytes(), dest)
        for case in cases:
            name = case["source"]
            middle = dest / name
            output = dest / (name + ".after")
            if "pre" in case:
                src = dest / ("empty-" + name.split(".")[0] + ".elf")
                assert sha(src) == case["pre"]
                command = [str(cli), str(src), "shared", str(middle), str(output)]
                subprocess.run([str(args.lake.resolve()), "env", "lean", "--run", *command],
                               check=True, cwd=args.mathlib, env=env)
                assert sha(src) == case["pre"] and sha(output) == case["end"]
            else:
                shift = int(name.split("-")[1].split(".")[0])
                middle.write_bytes(fixtures["duplicate"]((dest / "1.middle").read_bytes(), shift))
            assert sha(middle) == case["current"]
            output.write_bytes(b"refusal keeps this file\n")
            command = [str(removal), "remove", str(middle), str(output)]
            result = subprocess.run([str(args.lake.resolve()), "env", "lean", "--run", *command],
                                    cwd=args.mathlib, env=env, capture_output=True, text=True)
            assert result.returncode == case["remove_status"]
            assert (result.stdout + result.stderr).strip() == case["remove_message"]
            assert sha(output) == case["output"] and sha(middle) == case["current"]
            print(name, result.returncode, sha(output))


if __name__ == "__main__":
    main()
