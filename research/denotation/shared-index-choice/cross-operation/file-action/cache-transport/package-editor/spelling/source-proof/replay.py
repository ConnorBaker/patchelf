"""Recheck the original-file proof against the selected inherited sources and product."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
GRAPH = runpy.run_path(str(HERE.parents[2] / "source-proof/graph.py"))
MODULES = ("PoolWords", "Construction", "UsefulImage", "Original")
ROOTS = ("Original", "Patchelf.Main")


def capture(sdk, build, proof, product, env, roots=ROOTS):
    areas = (build, proof, product / ".lake/build/lib/lean")
    sdkroot = Path(subprocess.check_output([sdk / "lean", "--print-prefix"], text=True).strip())
    def record(name):
        rel = GRAPH["path"](name)
        candidates = (product / rel, product / ".lake/packages/Cli" / rel, build / rel, proof / rel)
        source = next(p for p in candidates if p.is_file())
        compiled = next(p / rel.with_suffix(".olean") for p in areas if (p / rel.with_suffix(".olean")).is_file())
        raw = subprocess.check_output([sdk / "lean", "--deps", source], env=env, text=True)
        imports = set()
        for path in map(Path, raw.splitlines()):
            if path.is_relative_to(sdkroot): continue
            base = next(p for p in areas if path.is_relative_to(p))
            imports.add(".".join(path.relative_to(base).with_suffix("").parts))
        return dict(source=GRAPH["digest"](source), imports=sorted(imports),
                    lines=len(source.read_bytes().splitlines()),
                    facets={ext: GRAPH["digest"](compiled.with_suffix(ext)) for ext in GRAPH["FACETS"]
                            if compiled.with_suffix(ext).is_file()})
    todo, seen = set(roots), {}
    with ThreadPoolExecutor(4) as pool:
        while todo:
            names = sorted(todo)
            seen.update(zip(names, pool.map(record, names)))
            todo = {dep for n in names for dep in seen[n]["imports"]} - seen.keys()
    return seen


def replay(sdk, proof, product, fixture, revision, record):
    with TemporaryDirectory(prefix="patchelf-spelling-proof-replay-") as work:
        root = Path(work)
        env = dict(os.environ, PATH=f"{sdk}:{os.environ['PATH']}",
                   LEAN_PATH=f"{root}:{proof}:{product}/.lake/build/lib/lean")
        for name in MODULES:
            shutil.copyfile(HERE / (name+".lean"), root / (name+".lean"))
            subprocess.run([sdk/"lean", "-DwarningAsError=true", "-DmaxHeartbeats=200000",
                            "-o", name+".olean", name+".lean"], cwd=root, env=env, check=True)
        graph = capture(sdk, root, proof, product, env)
        counts = {label: GRAPH["counts"](graph, rs) for label, rs in
                  [("ordinary", ["Patchelf.Main"]), ("source proof", ["Original"]), ("union", ROOTS)]}
        raw = json.dumps(dict(counts=counts, modules=graph), sort_keys=True, separators=(",", ":")).encode()
        receipt = HERE / ("bindings.json.gz" if revision == "v1" else "bindings-v2.json.gz")
        if not record:
            assert raw == gzip.decompress(receipt.read_bytes()), "source, dependency or facet mismatch"
        subprocess.run([sdk/"leanchecker", "--fresh", "Original"], cwd=root, env=env, check=True)
        subprocess.run([sdk/"lean", "-DwarningAsError=true", HERE/"Audit.lean"], cwd=root, env=env, check=True)
        cases = subprocess.check_output(["python3", HERE/"check.py", sdk/"lean", fixture], env=env)
        assert cases == (HERE/"cases.jsonl").read_bytes()
        single = subprocess.check_output(["python3", HERE/"requested-window.py", sdk/"lean", revision, "--proof"], env=env)
        outcomes = HERE / ("requested-proof.jsonl" if revision == "v1" else "requested-proof-v2.jsonl")
        if record:
            receipt.write_bytes(gzip.compress(raw, mtime=0))
            outcomes.write_bytes(single)
        else:
            assert outcomes.read_bytes() == single
        print(counts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ["sdk", "proof", "product", "fixture"]:
        parser.add_argument(arg, type=lambda s: Path(s).resolve())
    parser.add_argument("--record", action="store_true")
    parser.add_argument("--revision", choices=["v1","v2"], default="v1")
    args = parser.parse_args()
    replay(args.sdk, args.proof, args.product, args.fixture, args.revision, args.record)
