"""Replay the registered file entry on previous GNU inputs in two isolated Lake builds."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
SOURCE = runpy.run_path(str(HERE.parent / "missing-spelling.py"))
FILE_RUN = HERE.parents[2] / "FileRun.lean"
REPO = Path(subprocess.check_output(["git", "-C", HERE, "rev-parse", "--show-toplevel"], text=True).strip())
NEW = ("libboth.so:x", "libother.so:x")
SENTINEL = b"comparison destination\n"
HASH = lambda b: hashlib.sha256(b).hexdigest()


def run(sdk, baseline, product, evidence):
    env = {k: v for k, v in os.environ.items() if k not in ("LEAN_PATH", "LEAN_SRC_PATH")}
    env["PATH"] = str(sdk) + os.pathsep + env["PATH"]
    lake = sdk / "lake"
    builds = [("baseline", baseline), ("product", product)]
    checked = evidence / "product-bindings.json.gz"
    frozen = json.loads(gzip.decompress(checked.read_bytes()))
    snapshot = runpy.run_path(str(HERE / "bindings.py"))["snapshot"]
    for label, tree in builds:
        assert snapshot(sdk, tree, FILE_RUN) == frozen[label], f"unbound {label} compiler inputs"
    records = []
    with tempfile.TemporaryDirectory(prefix="patchelf-spelling-compare-") as temp:
        d = Path(temp)
        SOURCE["fixtures"](REPO, d)
        for name in ("split", "both", "none", "watch", "strict"):
            src = d / name
            original = src.read_bytes()
            SOURCE["loader"](src)
            for ids in ([79], [47], [47, 50]):
                outputs = {}
                for label, tree in builds:
                    dest = d / "output"
                    dest.write_bytes(SENTINEL)
                    argv = [lake, "env", "lean", "--run", FILE_RUN, *[f"25:{i}" for i in ids], "--",
                            "--replace-needed", "libboth.so", NEW[0], "--replace-needed", "libother.so",
                            NEW[1], "--output", dest, src]
                    start = time.perf_counter()
                    cmd = subprocess.run(argv, env=env, cwd=tree, capture_output=True, check=False)
                    elapsed = time.perf_counter()-start
                    data = dest.read_bytes()
                    assert not cmd.stdout and src.read_bytes() == original
                    assert cmd.returncode in (0, 1), cmd.stderr
                    if cmd.returncode:
                        assert data == SENTINEL and cmd.stderr
                    else:
                        assert not cmd.stderr
                        SOURCE["loader"](dest)
                        assert SOURCE["BASE"]["first_needed"](data) == tuple(x.encode() for x in NEW)
                    outputs[label] = dict(exit=cmd.returncode, stderr=cmd.stderr.decode(),
                                          output=HASH(data), seconds=round(elapsed, 5))
                before, after = outputs.values()
                if (name, ids) == ("strict", [47, 50]):
                    assert before["exit"] == 1 and after["exit"] == 0
                    assert after["output"] == "45fce618998392c99b0575e66814fd0d68320370a8a505c4ece7373e1b2afd7e"
                else:
                    assert (before["exit"], before["stderr"], before["output"]) == (
                        after["exit"], after["stderr"], after["output"]), (name,ids,outputs)
                records.append(dict(source=name, sha256=HASH(original), symbols=ids, results=outputs))
    print(json.dumps(dict(source="72e1b44db9fe7845f3d7c37fd6c53e75268bafef",
           patch=HASH((evidence/"product.patch").read_bytes()), runner=HASH(FILE_RUN.read_bytes()),
           bindings=HASH(checked.read_bytes()),
           results=records),indent=2))


if __name__ == "__main__":
    ap = argparse.ArgumentParser(__doc__)
    ap.add_argument("sdk_bin", type=Path)
    ap.add_argument("baseline_lean", type=Path)
    ap.add_argument("product_lean", type=Path)
    ap.add_argument("--evidence", type=Path, default=HERE)
    a = ap.parse_args()
    run(a.sdk_bin.resolve(), a.baseline_lean.resolve(), a.product_lean.resolve(), a.evidence.resolve())
