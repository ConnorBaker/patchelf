"""Measure the loaded Lean project from --deps, distinguishing repeated imports."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import sys


def measure(lean, names):
    roots = [Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    def project(path):
        for root in roots:
            if path.is_relative_to(root):
                return ".".join(path.relative_to(root).with_suffix("").parts)
        return None

    def module(name):
        relative = Path(*name.split(".")).with_suffix(".lean")
        source = next(root / relative for root in roots if (root / relative).is_file())
        deps = subprocess.check_output([lean, "--deps", source], text=True).splitlines()
        imports = Counter(k for line in deps if (k := project(Path(line).resolve())))
        return len(source.read_bytes().splitlines()), imports

    graph = {}
    pending = set(names)
    with ThreadPoolExecutor(5) as jobs:
        while pending:
            batch = sorted(pending)
            graph.update(zip(batch, jobs.map(module, batch), strict=True))
            pending = {k for name in batch for k in graph[name][1]} - graph.keys()
    for name, (_, uses) in sorted(graph.items()):
        for dep, count in uses.items():
            if count > 1:
                print(f"{name} imports {dep} {count} times")
    print(f"{len(graph)} modules")
    print(f"{sum(lines for lines, _ in graph.values())} physical Lean lines")
    print(f"{sum(len(uses) for _, uses in graph.values())} distinct project import edges")
    print(f"{sum(uses.total() for _, uses in graph.values())} project import occurrences")


if __name__ == "__main__":
    measure(sys.argv[1], sys.argv[2:] or ["Patchelf.Main", "SourceFile"])
