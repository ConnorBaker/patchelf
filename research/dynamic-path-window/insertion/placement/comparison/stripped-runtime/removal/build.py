"""Compile standalone trailing removal from the published source-consistent parent."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("parent-bundle", "parent-build", "lake", "mathlib", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    out = args.out.resolve()
    bundle, parent = args.parent_bundle.resolve(), args.parent_build.resolve()
    catalogue = json.loads((bundle / "manifest.json").read_text())
    result = json.loads((parent / "result.json").read_text())
    pinned = json.loads((here / "sources.json").read_text())
    env = {k: os.environ[k] for k in ("PATH", "HOME", "TMPDIR", "LANG", "LC_ALL", "ELAN_HOME") if k in os.environ}
    lake, mathlib = args.lake.resolve(), args.mathlib.resolve()
    assert result["status"] == "pass" and set(catalogue["modules"]) == set(result["sources"])
    modules = catalogue["modules"]
    inputs = {k: catalogue[k] for k in ("lean_commit", "lean_version", "mathlib_commit", "modules")}
    inputs["main_modules"] = sorted(catalogue["main_modules"])
    assert hashlib.sha256(json.dumps(inputs, sort_keys=True).encode()).hexdigest() == pinned["parent_compilation_inputs"]
    assert subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=mathlib, env=env, text=True).strip() == catalogue["mathlib_commit"]
    version = subprocess.check_output([lake, "env", "lean", "--version"], cwd=mathlib, env=env, text=True)
    assert catalogue["lean_commit"] in version and catalogue["lean_version"] in version
    for n, v in modules.items():
        r = result["sources"][n]
        assert sha(bundle / v["file"]) == v["sha256"] == r["source_sha256"], n
        assert sha(parent / "olean" / (n + ".olean")) == r["artifact_sha256"], n
    out.mkdir(parents=True, exist_ok=False)
    shutil.copytree(parent / "olean", out / "imports")
    prior = here.parent.parent / "trailing-path-removal"
    compiler = prior / "compile-leaf.py"
    assert sha(compiler) == pinned["leaf_compiler"]
    records = {}
    for n, expected in pinned["new_sources"].items():
        folder = prior if n == "TrailingPathRemoval" else here
        src = folder / "sources" / (n + ".lean")
        assert n not in modules and sha(src) == expected, n
        p = subprocess.run([sys.executable, compiler, out, n, src, lake, mathlib], check=True, env=env,
                           cwd=mathlib, text=True, stdout=subprocess.PIPE)
        r = json.loads(p.stdout)
        assert r["status"] == "pass", r
        records[n] = r
    # Main imports only the executable. Also verify the proof and CLI share one coherent environment.
    joint = out / "Together.lean"
    joint.write_text("import StrippedPathMeaning\nimport StrippedRemovalMain\n")
    env["LEAN_PATH"] = str(out / "imports")
    p = subprocess.run([lake, "env", "lean", "-DmaxHeartbeats=200000", joint], cwd=mathlib, env=env,
                       capture_output=True, text=True, check=True)
    assert p.stdout == p.stderr == ""
    shutil.copyfile(here / "run.py", out / "remove-rpath")
    (out / "remove-rpath").chmod(0o755)
    (out / "runner.json").write_text(json.dumps({"lake": str(lake), "mathlib": str(mathlib),
        "main": str(Path(records["StrippedRemovalMain"]["attempt"]) / "StrippedRemovalMain.lean")}, indent=2) + "\n")
    (out / "result.json").write_text(json.dumps(records, indent=2) + "\n")
    print(out / "remove-rpath")


if __name__ == "__main__":
    main()
