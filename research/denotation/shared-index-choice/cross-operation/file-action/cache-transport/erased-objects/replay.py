"""Rebuild the erasure proof on the cache-transport product and its source-proof tier."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
OWNED = ("ObjectReads", "ErasedObjects")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("sdk", type=Path, help="Lean 4.29.1 bin directory")
    ap.add_argument("inputs", type=Path, help="directory holding the pinned early and late GNU inputs")
    ap.add_argument("tiers", type=Path, nargs="+", help="compiled source-proof and product roots, in lookup order")
    ap.add_argument("--cost", action="store_true", help="also repeat VM timing observations")
    args = ap.parse_args()
    sdk, inputs = args.sdk.resolve(), args.inputs.resolve()
    snapshot = json.loads((HERE / "receipt.json").read_text())
    tables = runpy.run_path(str(HERE.parent / "controls.py"))
    with tempfile.TemporaryDirectory(prefix="patchelf-erased-object-replay-") as tmp:
        work = Path(tmp)
        tiers = [work, *(p.resolve() for p in args.tiers)]
        env = os.environ | {"LEAN_PATH": os.pathsep.join(map(str, tiers)), "PATH": str(sdk) + os.pathsep + os.environ["PATH"]}

        def command(*arguments):
            return subprocess.run(arguments, cwd=work, env=env, capture_output=True, text=True)

        for name in OWNED:
            source = work / (name + ".lean")
            shutil.copyfile(HERE / source.name, source)
            r = command(sdk / "lean", "-j1", "-DmaxHeartbeats=200000", "-DwarningAsError=true",
                        "-o", name + ".olean", source.name)
            assert r.returncode == 0, (r.stdout, r.stderr)
            expected = snapshot["modules"][name]
            assert digest(source) == expected["source"] and digest(source.with_suffix(".olean")) == expected["olean"]
        audit = command(sdk / "lean", "-j1", "-DwarningAsError=true", HERE / "Audit.lean")
        assert audit.returncode == 0 and audit.stdout.splitlines() == snapshot["kernel_audit"], (audit.stdout, audit.stderr)
        r = command(sdk / "leanchecker", "--fresh", "ErasedObjects")
        assert r.returncode == 0, (r.stdout, r.stderr)
        for layout in ("early", "late"):
            positive = inputs / layout
            negative = work / (layout + "-note")
            negative.write_bytes(tables["note_owner"](positive))
            for src in (positive, negative):
                assert digest(src) == snapshot["input_sha256"][src.name]
                for ids in ((47, 50), (50,), (47,), (999,)):
                    r = command(sdk / "lean", "-DwarningAsError=true", "--run", HERE / "Case.lean", src, *map(str, ids))
                    accepts = 999 not in ids and (src == positive or 47 not in ids)
                    if accepts:
                        assert r.returncode == 0 and "actual fresh fields" in r.stdout, (r.stdout, r.stderr)
                    else:
                        assert r.returncode == 1 and "missing enrolled symbol occurrence" in r.stderr, (r.stdout, r.stderr)
                    print(src.name, ids, "admitted" if accepts else "declined")
        if args.cost:
            r = command(sdk / "lean", "-DwarningAsError=true", "--run", HERE / "Cost.lean", inputs / "early", inputs / "late")
            assert r.returncode == 0, (r.stdout, r.stderr)
            print(r.stdout, end="")


if __name__ == "__main__":
    main()
