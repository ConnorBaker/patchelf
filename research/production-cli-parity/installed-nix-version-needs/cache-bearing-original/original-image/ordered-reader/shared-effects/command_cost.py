"""Recompute both compiled closure totals using the source-bound enrollment delta."""
import gzip
import json
from pathlib import Path
import subprocess
import sys
p = Path(__file__).resolve().parent
baseline = "research/production-cli-parity/installed-nix-version-needs/cache-bearing-original/shared-fitting-check/closure.json.gz"
old = json.loads(gzip.decompress(subprocess.check_output(["git", "show", f"f9181564:{baseline}"], cwd=sys.argv[1])))
patch = json.loads(gzip.decompress((p/"command-delta.json.gz").read_bytes()))
new = old | patch
def cost(graph):
    seen = set()
    def go(n):
        if n in seen:
            return
        seen.add(n)
        for dep in graph[n]["direct"]:
            if isinstance(graph[n]["direct"], dict):
                binding = graph[n]["direct"][dep]
                digest = binding[".olean"] if isinstance(binding, dict) else binding
                assert digest == graph[dep]["facets"][".olean"], (n,dep)
            go(dep)
    go("CacheOriginalCommand")
    return [len(seen), sum(graph[n]["physical"] for n in seen), sum(graph[n]["nonblank"] for n in seen)]
expected = json.loads((p/"command-cost.json").read_bytes())
assert cost(old) == expected["old"] and cost(new) == expected["new"]
print(cost(old), cost(new))
