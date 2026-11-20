"""Count the project source imported by three frozen production roots, including meta imports."""
import argparse
import concurrent.futures
import functools
import json
import subprocess
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--project", type=Path, required=True)
parser.add_argument("--lake", type=Path, required=True)
args = parser.parse_args()
project = args.project.resolve()
sources = {
    ".".join(f.relative_to(project).with_suffix("").parts): f
    for f in (project / "Patchelf").rglob("*.lean")
}

def dependencies(name):
    result = subprocess.run([args.lake.resolve(), "env", "lean", "--deps", sources[name]],
                            cwd=project, text=True, capture_output=True, check=True)
    modules = set()
    for line in result.stdout.splitlines():
        parts = Path(line).with_suffix("").parts
        if "Patchelf" in parts:
            module = ".".join(parts[parts.index("Patchelf"):])
            if module in sources:
                modules.add(module)
    return name, sorted(modules)

roots = ("Patchelf.Elf.MappedVersym", "Patchelf.Elf.MappedRequirements", "Patchelf.Main")
graph = {}
pending = set(roots)
with concurrent.futures.ThreadPoolExecutor(4) as workers:
    while pending:
        graph.update(workers.map(dependencies, sorted(pending)))
        pending = {m for deps in graph.values() for m in deps} - graph.keys()

@functools.cache
def closure(name):
    return {name}.union(*(closure(parent) for parent in graph[name]))

def count(files):
    lines = [f.read_bytes().splitlines() for f in files]
    return {"files": len(lines), "physical": sum(map(len, lines)),
            "nonblank": sum(bool(line.strip()) for rows in lines for line in rows)}

here = Path(__file__).resolve().parent
print(json.dumps({"production": {n: count(sources[m] for m in closure(n)) for n in roots},
                  "source_graph": graph, "research": {
                      f.name: count([f]) for f in sorted(here.glob("*.lean"))}}, indent=2))
