"""Compile the validator, its callers and the exact previous-result comparison."""
import argparse
import concurrent.futures
import graphlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

here = Path(__file__).resolve().parent
repo = Path(subprocess.check_output(["git", "-C", here, "rev-parse", "--show-toplevel"], text=True).strip())
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--lean", type=Path, required=True)
parser.add_argument("--out", type=Path, required=True, help="fresh output directory")
args = parser.parse_args()
out = args.out.resolve()
out.mkdir(parents=True, exist_ok=False)
lib = out / "lib"
lib.mkdir()
source = repo / "lean"
files = {".".join(p.relative_to(source).with_suffix("").parts): p
         for p in (source / "Patchelf").rglob("*.lean")}
imports = re.compile(r"^(?:(?:public|private|meta) )*import (?:all )?([\w. ]+)", re.M)
deps = {module: {name for group in imports.findall(path.read_text())
                 for name in group.split() if name in files} for module, path in files.items()}
roots = ["Patchelf.Elf." + name for name in
         ("Validate", "LayoutEngine", "GrowEOF", "RelocateSymbolsProofs", "ByteRoundtrip")]

def closure(module):
    return {module} | set().union(*(closure(other) for other in deps[module]))

required = set().union(*(closure(module) for module in roots))
env = {**os.environ, "LEAN_PATH": str(lib)}

def compile_module(module):
    path = files[module].relative_to(source)
    artifact = lib / path.with_suffix(".olean")
    artifact.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run([args.lean, "-o", artifact, path], cwd=source, env=env, check=True)
    print(module, flush=True)

order = graphlib.TopologicalSorter({m: deps[m] for m in required})
order.prepare()
with concurrent.futures.ThreadPoolExecutor(4) as workers:
    while order.is_active():
        ready = order.get_ready()
        list(workers.map(compile_module, ready))
        order.done(*ready)
comparison = out / "Compare.lean"
comparison.write_bytes(subprocess.check_output([sys.executable, here / "comparator.py"], cwd=repo))
subprocess.run([args.lean, "-DwarningAsError=true", "-o", lib / "Compare.olean", comparison.name],
               cwd=out, env=env, check=True)
print(json.dumps({m: {"modules": len(closure(m)), "lines": sum(
    len(files[n].read_text().splitlines()) for n in closure(m))} for m in roots}, indent=2))
print("Fresh modules:", len(required))
