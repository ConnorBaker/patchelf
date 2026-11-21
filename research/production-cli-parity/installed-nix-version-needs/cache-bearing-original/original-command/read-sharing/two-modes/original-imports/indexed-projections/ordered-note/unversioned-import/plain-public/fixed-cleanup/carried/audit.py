"""Verify the compiler's resolved direct research imports for the carried caller."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess

def audit(sdk, packet, src, lib):
    graph = json.load(gzip.open(packet.parent / "results/manifest.json.gz"))["joint"]
    delta = json.loads((packet / "bindings.json").read_text())
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    def find(n, suffix, roots):
        rel = Path(*n.split(".")).with_suffix(suffix)
        return next(root / rel for root in roots if (root / rel).is_file())
    selected = {n: find(n,".olean",lib).resolve() for n in graph}
    for n, obj in selected.items():
        assert sha(obj) == (delta.get(n) or graph[n])["olean"], n
    mapped = {p: n for n,p in selected.items()}
    env = {**os.environ, "LEAN_PATH":os.pathsep.join(map(str,lib))}
    edges = 0
    for n, row in graph.items():
        p = find(n, ".lean", [packet / "source"] + src)
        assert sha(p) == (delta.get(n) or row)["source"], (n,p)
        deps = subprocess.check_output([sdk, "--deps", p], env=env, text=True).splitlines()
        resolved = set()
        for path in map(Path,deps):
            path = path.resolve()
            if path in mapped:
                resolved.add(mapped[path])
            else:
                assert path.is_relative_to(sdk.parents[1]/"lib/lean"), (n,path)
        assert resolved == set(row["direct"]), (n,resolved ^ set(row["direct"]))
        edges += len(resolved)
    print(f"{len(graph)} modules and {edges} compiler-resolved imports matched")
