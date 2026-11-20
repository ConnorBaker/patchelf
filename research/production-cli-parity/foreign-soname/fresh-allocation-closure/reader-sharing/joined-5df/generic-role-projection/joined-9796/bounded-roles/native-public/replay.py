#!/usr/bin/env python3
"""Strict research-only replay, using the supplied built B product."""
import argparse
import concurrent.futures
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tarfile

def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--product", type=Path, required=True, help="built Lean project directory, containing lean-toolchain and .lake")
    ap.add_argument("--sdk", type=Path, required=True, help="Lean 4.29.1 distribution containing bin/lean")
    ap.add_argument("--out", type=Path, required=True, help="new directory")
    ap.add_argument("--jobs", type=int, default=2)
    args = ap.parse_args()
    if args.jobs < 1:
        ap.error("--jobs must be positive")
    product, sdk, out = (path.resolve() for path in [args.product, args.sdk, args.out])
    lean = sdk / "bin/lean"
    version = subprocess.check_output([lean, "--version"], text=True)
    if "4.29.1" not in version:
        raise ValueError(version)
    packet = Path(__file__).resolve().parent
    manifest = json.loads(gzip.decompress((packet / "sources.json.gz").read_bytes()))
    out.mkdir(exist_ok=False)
    sources, imports, logs = (out / part for part in ["src", "imports", "logs"])
    for directory in [sources, imports, logs]:
        directory.mkdir()
    with tarfile.open(packet / "proofs.tar.gz") as tar:
        tar.extractall(sources, filter="data")
    todo = set()
    done = set()
    for name, entry in manifest.items():
        if entry["owner"] == "research":
            if digest(sources / (name + ".lean")) != entry["source"]:
                raise ValueError(name + " source")
            todo.add(name)
            continue
        package = product / ".lake/packages/Cli" if entry["owner"] == "Cli" else product
        if digest(package / (name + ".lean")) != entry["source"]:
            raise ValueError(name + " production source")
        for ext, expected in entry["facets"].items():
            source = package / ".lake/build/lib/lean" / (name + ext)
            if digest(source) != expected:
                raise ValueError(name + ext + " product binding")
            target = imports / (name + ext)
            target.parent.mkdir(parents=True, exist_ok=True)
            target.symlink_to(source)
        done.add(name)
    env = os.environ | {"LEAN_PATH": str(imports)}
    def compile_one(name):
        obj = imports / (name + ".olean")
        obj.parent.mkdir(exist_ok=True, parents=True)
        cmd = [lean, "-j1", "-DwarningAsError=true", "-DmaxHeartbeats=200000",
               "-o", obj, sources / (name + ".lean")]
        log = logs / (name.replace("/", ".") + ".txt")
        with log.open("wb") as output:
            subprocess.run(cmd, cwd=sources, env=env, stdout=output, stderr=subprocess.STDOUT, check=True)
        return name, digest(obj)
    actual = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as workers:
        while todo:
            ready = sorted(name for name in todo if set(manifest[name]["imports"]) <= done)
            if not ready:
                raise ValueError("dependency graph contains a cycle")
            for name, value in workers.map(compile_one, ready):
                done.add(name)
                todo.remove(name)
                actual[name] = value
    equal = [name for name, value in actual.items() if value == manifest[name]["facets"][".olean"]]
    summary = {"sdk": version.strip(), "research": len(actual), "matching_artifacts": len(equal),
               "different_artifacts": sorted(set(actual) - set(equal)), "artifacts": actual}
    (out / "replay.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(f"{len(actual)} research leaves compiled, {len(equal)} original .olean hashes matched")
    print((logs / "NativeBoth.txt").read_text().strip())
    if summary["different_artifacts"]:
        raise SystemExit("research artifact mismatch; see replay.json")

if __name__ == "__main__":
    main()
