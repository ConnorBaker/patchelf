"""Rebuild the projection and its actual restore caller against a canonical Useful313 parent."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for field in ("parent-bundle", "parent-build", "lake", "mathlib", "out"):
        p.add_argument("--" + field, type=Path, required=True)
    args = p.parse_args()
    here = Path(__file__).resolve().parent
    out = args.out.resolve()
    lake, mathlib = args.lake.resolve(), args.mathlib.resolve()
    comparison = here.parent
    env = {k: os.environ[k] for k in ("PATH", "HOME", "TMPDIR", "LANG", "LC_ALL", "ELAN_HOME") if k in os.environ}
    subprocess.run([sys.executable, comparison / "stripped-runtime/removal/build.py",
                    "--parent-bundle", args.parent_bundle.resolve(), "--parent-build", args.parent_build.resolve(),
                    "--lake", lake, "--mathlib", mathlib, "--out", out], check=True, env=env)
    inverse = comparison / "trailing-reactivation"
    inverse_sources = json.loads((inverse / "evidence/build.json").read_bytes())["sources"]
    sources = [inverse / "sources" / (name + ".lean") for name in ("TrailingReactivation", "TrailingRestoration")]
    for path in sources:
        assert digest(path) == inverse_sources[path.stem]["source_sha256"]
    sources.extend([here / "PathOrderProjection.lean", here / "RestoredPathObservation.lean"])
    records = {}
    for path in sources:
        assert not (out / "imports" / (path.stem + ".olean")).exists()
        run = subprocess.run([sys.executable, comparison / "trailing-path-removal/compile-leaf.py",
                              out, path.stem, path, lake, mathlib], capture_output=True, text=True, check=True, env=env)
        summary = json.loads(run.stdout)
        assert summary["status"] == "pass"
        detail = json.loads((Path(summary["attempt"]) / "record.json").read_bytes())
        records[path.stem] = {k: detail[k] for k in ("source_sha256", "artifact_sha256", "owned_declarations", "axioms")}
    receipt = {"parent_manifest_sha256": digest(args.parent_bundle / "manifest.json"),
               "parent_result_sha256": digest(args.parent_build / "result.json"),
               "fresh_leaf_records": records}
    (out / "projection.json").write_text(json.dumps(receipt, indent=2) + "\n")


if __name__ == "__main__":
    main()
