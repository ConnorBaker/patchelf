"""Build the original-command f2134dcb proof and check its archived compiler inputs."""
import argparse
import concurrent.futures
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tarfile
import urllib.request

parser = argparse.ArgumentParser(description=__doc__)
for key in ("repo", "sdk", "work"):
    parser.add_argument("--" + key, required=True, type=Path)
parser.add_argument("--cli", type=Path, help="optional local Lean Cli source checkout")
parser.add_argument("--jobs", default=2, type=int)
parser.add_argument("--verify-existing", type=Path, help="source-audit a previously rehydrated prefix without recompilation")
parser.add_argument("--snapshot-only", action="store_true", help="test recovery using only Git blobs in the checkout's HEAD tree")
args = parser.parse_args()
repo, sdk, work = (p.resolve() for p in (args.repo, args.sdk, args.work))
packet = Path(__file__).resolve().parent.parent
records = json.loads(gzip.decompress((packet / "closure.json.gz").read_bytes()))
routes = json.loads(gzip.decompress((packet / "source-routes.json.gz").read_bytes()))
src, lib, logs = (work / name for name in ("src", "lib", "logs"))
if args.verify_existing:
    lib = args.verify_existing.resolve(strict=True)
for directory in (src, logs) if args.verify_existing else (src, lib, logs):
    directory.mkdir(parents=True, exist_ok=False)
env = dict(os.environ, LEAN_PATH=str(lib), PATH=str(sdk / "bin") + ":" + os.environ["PATH"])
cli_rev = "7802da01beb530bf051ab657443f9cd9bc3e1a29"

def gitfile(ref, path):
    result = subprocess.run(["git", "-C", repo, "show", ref + ":" + path], capture_output=True)
    return None if result.returncode else result.stdout

def digest(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()

def check(path, expected):
    if digest(path) != expected:
        raise ValueError(f"unexpected SHA-256 for {path}")

blobs = json.loads(gzip.decompress((packet / "read-sharing/source-blobs.json.gz").read_bytes()))
tree = None
if args.snapshot_only:
    rows = subprocess.check_output(["git", "-C", repo, "ls-tree", "-rz", "HEAD"]).split(b"\0")
    tree = {row.split(b"\t")[0].split()[2].decode() for row in rows if row}
with tarfile.open(packet / "read-sharing/unmerged-sources.tar.gz") as detached:
    for name, (ref, path) in routes.items():
        if ref == "packet":
            data = (packet / path).read_bytes()
        elif ref == "external-Cli-package":
            if args.cli:
                data = (args.cli / path).read_bytes()
            else:
                url = f"https://raw.githubusercontent.com/leanprover/lean4-cli/{cli_rev}/{path}"
                with urllib.request.urlopen(url, timeout=60) as response:
                    data = response.read()
        else:
            data = None if args.snapshot_only else gitfile(ref, path)
            if data is None and (tree is None or blobs[name] in tree):
                obj = subprocess.run(["git", "-C", repo, "cat-file", "blob", blobs[name]], capture_output=True)
                if obj.returncode == 0:
                    data = obj.stdout
            if data is None or hashlib.sha256(data).hexdigest() != records[name]["sourceSha"]:
                data = detached.extractfile(name + ".lean").read()
        source = src / Path(*name.split(".")).with_suffix(".lean")
        source.parent.mkdir(parents=True, exist_ok=True)
        source.write_bytes(data)
        check(source, records[name]["sourceSha"])

# Flags uses include_str on a path outside the Lean source directory.
(work / "version").write_bytes(gitfile("HEAD", "version") if args.snapshot_only else (gitfile("f8fa9433", "version") or gitfile("HEAD", "version")))
check(work / "version", "6f15c2bfbd4fb58b7b84f0a8f8036f4d6f3112cd3f0cb759dffe86cdd696b650")
for path, checksum in {k: h for r in records.values() for k, h in r["sdk"].items()}.items():
    check(sdk / path, checksum)

delta = json.loads((packet / "read-sharing/fresh-delta.json").read_text())

def expected(name, suffix, archived):
    original = records[name]["facets"][suffix]
    if archived != original:
        raise ValueError(f"inconsistent archive binding for {name}{suffix}")
    if suffix in delta.get(name, {}):
        row = delta[name][suffix]
        if row["archived"] != original:
            raise ValueError(f"inconsistent fresh comparison for {name}{suffix}")
        return row["fresh"]
    return original

def build(name):
    record = records[name]
    stem = Path(*name.split("."))
    for dep, facets in record["direct"].items():
        for suffix, checksum in facets.items():
            check(lib / Path(*dep.split(".")).with_suffix(suffix), expected(dep, suffix, checksum))
    obj = (lib / stem).with_suffix(".olean")
    if args.verify_existing:
        for suffix, checksum in record["facets"].items():
            check(obj.with_suffix(suffix), expected(name, suffix, checksum))
        return
    obj.parent.mkdir(parents=True, exist_ok=True)
    flags = []
    ref, route = routes[name]
    if ".olean.private" in record["facets"] and (route.startswith("lean/") or ref == "external-Cli-package"):
        package = "Cli" if ref == "external-Cli-package" else "patchelf"
        setup = logs / (name + ".setup.json")
        setup.write_text(json.dumps(dict(name=name, package=package, isModule=True, importArts={}, plugins=[], dynlibs=[], options={})))
        flags = ["--setup", str(setup)]
    with (logs / (name + ".log")).open("w") as log:
        subprocess.run([sdk / "bin/lean", *flags, "-DwarningAsError=true", "-o", obj, stem.with_suffix(".lean")],
                       cwd=src, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
    for suffix, checksum in record["facets"].items():
        check((lib / stem).with_suffix(suffix), expected(name, suffix, checksum))

done, waiting, active = set(), set(records), {}
with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
    while waiting or active:
        for name in sorted(waiting):
            if len(active) == args.jobs:
                break
            if set(records[name]["direct"]) <= done:
                waiting.remove(name)
                active[pool.submit(build, name)] = name
        if not active:
            raise ValueError("cyclic module roster")
        for job in concurrent.futures.wait(active, return_when=concurrent.futures.FIRST_COMPLETED).done:
            name = active.pop(job)
            job.result()
            done.add(name)
subprocess.run([sdk / "bin/leanchecker", "OriginalResourceCommand"], cwd=lib, env=env, check=True)
print(f"Verified {len(done)} modules, all source hashes and registered imports, {len(delta)} historical artifact differences.")
