"""Measure actual Lean imports and verify all project facet bindings in the Lake setups."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from functools import cache
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess


@cache
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def snapshot(sdk, tree, runner):
    packages = [tree, tree / ".lake/packages/Cli"]
    lib_roots = {base / ".lake/build/lib/lean":base for base in packages}
    def owner(name):
        return packages[1] if name.startswith("Cli.") else tree
    env = os.environ.copy()
    env["PATH"] = str(sdk) + os.pathsep + env["PATH"]
    env["LEAN_PATH"] = subprocess.check_output([sdk/"lake", "env", "printenv", "LEAN_PATH"],
                                                 env=env, cwd=tree, text=True).strip()
    def dependencies(source):
        deps = subprocess.check_output([sdk/"lean", "--deps", source], env=env, cwd=tree, text=True).splitlines()
        return [".".join(Path(line).resolve().relative_to(lib).with_suffix("").parts)
                for line in deps for lib in lib_roots if Path(line).resolve().is_relative_to(lib)]
    def inspect(name):
        stem = Path(*name.split("."))
        base = owner(name)
        lib = base/".lake/build/lib/lean"
        ir = base/".lake/build/ir"
        src = base/stem.with_suffix(".lean")
        info = json.loads((ir/stem.with_suffix(".setup.json")).read_bytes())
        assert info["name"] == name
        used = 0
        for mod, artifacts in info["importArts"].items():
            if not mod.startswith(("Patchelf.", "Cli.")):
                continue
            for item in map(Path, artifacts):
                assert item.is_file() and item.resolve() == (owner(mod)/".lake/build/lib/lean"/Path(*mod.split("."))).with_suffix(
                    "".join(item.suffixes))
                used += 1
        files = {suffix:digest((lib/stem).with_suffix(suffix)) for suffix in (
            ".olean", ".olean.private", ".olean.server", ".ir", ".ilean")}
        return dict(source=digest(src), lines=len(src.read_bytes().splitlines()),
                    imports=dependencies(src), bound_artifacts=used, facets=files)
    mods = {}
    roots = [*dependencies(runner), "Patchelf.Main"]
    pending = set(roots)
    with ThreadPoolExecutor(5) as jobs:
        while pending:
            names = sorted(pending)
            mods.update(zip(names, jobs.map(inspect, names), strict=True))
            pending = {d for n in names for d in mods[n]["imports"]} - mods.keys()
    def cost(root):
        pending, seen = {root}, set()
        while pending:
            seen.update(pending)
            pending = {d for n in pending for d in mods[n]["imports"]} - seen
        return dict(modules=len(seen), physical=sum(mods[n]["lines"] for n in seen),
                    edges=sum(len(set(mods[n]["imports"])) for n in seen),
                    occurrences=sum(len(mods[n]["imports"]) for n in seen))
    return dict(cost={n:cost(n) for n in roots},modules=mods)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for field in ("sdk_bin", "baseline_lean", "product_lean", "output"):
        parser.add_argument(field, type=Path)
    a = parser.parse_args()
    runner = Path(__file__).resolve().parents[3] / "FileRun.lean"
    states = {name:snapshot(a.sdk_bin.resolve(), tree.resolve(), runner) for name, tree in [
        ("baseline",a.baseline_lean),("product",a.product_lean)]}
    print(json.dumps({n:s["cost"] for n,s in states.items()}, indent=2))
    a.output.write_bytes(gzip.compress(json.dumps(states, sort_keys=True).encode(),mtime=0))
