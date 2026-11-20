"""Check the pinned closure or rebuild its research modules against the frozen product."""
import argparse
from functools import cache
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--sdk", required=True, type=Path)
parser.add_argument("--product", required=True, type=Path, help="The built joined Lean project directory")
parser.add_argument("--imports", type=Path, help="Research artifact prefix from the bounded build")
parser.add_argument("--rebuild", action="append", default=[], help="A research module to rebuild with its source-dependent clients")
parser.add_argument("--out", type=Path, required=True, help="A fresh workspace")
args = parser.parse_args()
packet = Path(__file__).resolve().parent.parent
catalog = json.loads(gzip.decompress((packet / "verification/sources.json.gz").read_bytes()))
donor = "research/production-cli-parity/installed-nix-version-needs/new-spelling/direct-ordinary-d18"
def donor_file(path):
    return subprocess.check_output(["git","show",f"2b6f0e40:{donor}/{path}"],cwd=packet)
donor198 = "research/production-cli-parity/path-version-needs/fitting-source-choice/mode-source/checked"
def prior(path):
    return subprocess.check_output(["git","show",f"198b29cb:{os.path.normpath(os.path.join(donor198, path))}"],cwd=packet)
baseline = json.loads(gzip.decompress(prior("verification/sources.json.gz")))
old_catalog = json.loads(gzip.decompress(donor_file("verification/sources.json.gz")))
old_sources = json.loads(gzip.decompress(donor_file("verification/unchanged-source.json.gz")))
sdk, product, target = args.sdk.resolve(), args.product.resolve(), args.out.resolve()
target.mkdir(parents=True, exist_ok=False)
src, lib = target / "source", target / "imports"
src.mkdir()
lib.mkdir()
env = dict(os.environ, LEAN_PATH=str(lib), PATH=str(sdk / "bin") + os.pathsep + os.environ["PATH"])

@cache
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def artifact(module):
    return Path(*module.split(".")).with_suffix(".olean")

def check(p, expected_hash):
    if digest(p) != expected_hash:
        raise ValueError(f"Incorrect hash at {p}")

def bind(origin, destination, facets):
    for suffix, h in facets.items():
        p = Path(str(origin.with_suffix("")) + suffix)
        check(p, h)
        q = Path(str(destination.with_suffix("")) + suffix)
        if destination.name == "ModeOutcome.olean":
            shutil.copyfile(p, q)  # leanchecker enumerates ordinary files in its search path.
        else:
            q.symlink_to(p)

todo = set(catalog)
done = {}
forced = set(args.rebuild)
if forced - todo:
    raise ValueError(f"Unknown module names {forced - todo}")
while todo:
    pending = sorted(n for n in todo if catalog[n]["direct"].keys() <= done.keys())
    if not pending:
        raise ValueError("Cycle or absent import")
    for n in pending:
        r = catalog[n]
        rel = artifact(n)
        out = lib / rel
        out.parent.mkdir(parents=True, exist_ok=True)
        if r["category"] == "research":
            f = (src / rel).with_suffix(".lean")
            f.parent.mkdir(parents=True, exist_ok=True)
            if baseline[n]["sourceSha"] != r["sourceSha"]:
                if n in {"SectionsChanged", "Upper"}:
                    shutil.copyfile(packet / r["file"], f)
                elif n == "FitSelectors":
                    ref, name = "9b1387c8", "coordinate/FitSelectors.lean"
                else:
                    ref, name = "b45b6029", "joined-47/" + r["file"]
                if n not in {"SectionsChanged", "Upper"}:
                    f.write_bytes(subprocess.check_output(["git","show",f"{ref}:{donor198}/{name}"],cwd=packet))
            elif "file" in baseline[n]:
                f.write_bytes(prior(baseline[n]["file"]))
            else:
                if "file" in old_catalog[n]:
                    f.write_bytes(donor_file(old_catalog[n]["file"]))
                else:
                    f.write_bytes(old_sources[n].encode())
            check(f, r["sourceSha"])
            rebuild = args.imports is None or n in forced or any(done[m] for m in r["direct"])
            if rebuild:
                subprocess.run([sdk / "bin/lean", "-DwarningAsError=true", "--root=" + str(src), "-o", out, f],
                               check=True, env=env, cwd=src)
                check(out, r["artifactSha"])
            else:
                bind(args.imports.resolve() / rel, out, r["facets"])
        else:
            project = product / ".lake/packages/Cli" if r["category"] == "Cli" else product
            f = (project / rel).with_suffix(".lean")
            check(f, r["sourceSha"])
            bind(project / ".lake/build/lib/lean" / rel, out, r["facets"])
            rebuild = False
        deps = subprocess.check_output([sdk / "bin/lean", "--deps", f], env=env, text=True).splitlines()
        resolved = {}
        frontier = {}
        for value in map(Path, deps):
            if value.is_relative_to(lib):
                m = ".".join(value.relative_to(lib).with_suffix("").parts)
                resolved[m] = digest(value)
            elif value.is_relative_to(sdk):
                frontier[str(value.relative_to(sdk))] = digest(value)
            else:
                raise ValueError(f"Foreign dependency {value}")
        if resolved != {m: x[".olean"] for m, x in r["direct"].items()} or frontier != r["sdk"]:
            raise ValueError(f"Compiler import binding mismatch for {n}")
        done[n] = rebuild
        todo.remove(n)
subprocess.run([sdk / "bin/leanchecker", "ModeOutcome"], cwd=src, env=env, check=True)
print(json.dumps({"verified":len(done),"rebuilt":sum(done.values()),"kernel":"ModeOutcome"}, sort_keys=True))
