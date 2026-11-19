"""Compile the additive removal comparison from a source-consistent 313-module parent."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def parent_key(manifest):
    """The caller sets new roots. Module contents, interfaces and CLI classification are pinned."""
    project = {k: manifest[k] for k in ("lean_commit", "lean_version", "mathlib_commit", "modules")}
    project["main_modules"] = sorted(manifest["main_modules"])
    return hashlib.sha256(json.dumps(project, sort_keys=True).encode()).hexdigest()


def main():
    args = argparse.ArgumentParser(description=__doc__)
    for name in ("parent-bundle", "parent-build", "lake", "mathlib", "out"):
        args.add_argument("--" + name, required=True, type=Path)
    args.add_argument("--jobs", type=int, default=3)
    params = args.parse_args()
    here = Path(__file__).resolve().parent
    old = params.parent_bundle.resolve()
    parent = params.parent_build.resolve()
    root = params.out.resolve()
    root.mkdir(parents=True, exist_ok=False)
    bundle = root / "bundle"
    (bundle / "sources").mkdir(parents=True)
    pins = json.loads((here / "sources.json").read_text())
    manifest = json.loads((old / "manifest.json").read_text())
    assert parent_key(manifest) == pins["parent_compilation_inputs"], "parent compilation inputs"
    result = json.loads((parent / "result.json").read_text())
    assert result["status"] == "pass" and set(result["sources"]) == set(manifest["modules"])
    for name, module in manifest["modules"].items():
        source = old / module["file"]
        record = result["sources"][name]
        assert digest(source) == module["sha256"] == record["source_sha256"], name
        assert digest(parent / "olean" / (name + ".olean")) == record["artifact_sha256"], name
        shutil.copyfile(source, bundle / module["file"])
    for name, module in pins["modules"].items():
        source = here / module["file"]
        assert name not in manifest["modules"] and digest(source) == module["sha256"], name
        shutil.copyfile(source, bundle / module["file"])
        manifest["modules"][name] = module
    manifest["roots"] = pins["roots"]
    manifest["main_modules"].extend(pins["mains"])
    (bundle / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    runner = here.parent / "named-schedule" / "source-reverse.py"
    assert digest(runner) == "2c3ba6881759b8868ed0181b30d61ea3efda5a2a204f65f7d8a2bbe1e9c4697c"
    env = {k: os.environ[k] for k in ("PATH", "HOME", "TMPDIR", "LANG", "LC_ALL", "ELAN_HOME") if k in os.environ}
    env["INSERTION_FROZEN_BUNDLE"] = str(bundle)
    subprocess.run([sys.executable, str(runner), "--parent", str(parent), "--lake",
                    str(params.lake.resolve()), "--mathlib", str(params.mathlib.resolve()),
                    "--jobs", str(params.jobs)], env=env, check=True)


if __name__ == "__main__":
    main()
