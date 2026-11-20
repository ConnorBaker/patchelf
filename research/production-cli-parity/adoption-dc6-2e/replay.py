#!/usr/bin/env python3
"""Read-only tree/ancestry audit; no compiler, network, or fixture execution."""
import json
import subprocess

def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()

def tree(ref):
    return {row.split("\t", 1)[1]: row.split()[2]
            for row in git("ls-tree", "-r", ref).splitlines()}

def ancestor(a, b):
    return subprocess.run(["git", "merge-base", "--is-ancestor", a, b]).returncode == 0

selected, published, current, upstream = "dc6fa644", "5bcfa3e0", "2e1ce7d0", "2b4b49d3"
st, pt, ct, ut = map(tree, [selected, published, current, upstream])
assert git("rev-parse", selected + ":lean") == git("rev-parse", published + ":lean")
assert ancestor(published, current) and ancestor(upstream, current)
assert not ancestor(selected, current)
upstream_delta = [p for p in ut if ut[p] != ct.get(p)]
assert sorted(upstream_delta) == [".gitignore", "flake.lock", "flake.nix"]
assert not [p for p in st if p.startswith("lean/") and p not in ct]
assert st["lean/Patchelf/Elf/SectionOps.lean"] == ct["lean/Patchelf/Elf/SectionOps.lean"]
assert not [p for p in pt if p.startswith("research/") and pt[p] != ct.get(p)]
out = {
    "commits": {r: git("rev-parse", r) for r in [selected, published, current, upstream]},
    "selected_published_lean_tree": git("rev-parse", selected + ":lean"),
    "selected_current_merge_base": git("merge-base", selected, current),
    "upstream_changed_paths": upstream_delta,
    "selected_lean_missing_paths": [],
    "published_research_changed_or_missing": [],
    "research_counts": {r: sum(p.startswith("research/") for p in t)
                        for r, t in [(selected, st), (published, pt), (current, ct)]},
    "all_tracked_lean": {},
}
for ref, files in [(selected, st), (published, pt), (current, ct)]:
    sources = [p for p in files if p.startswith("lean/") and p.endswith(".lean")]
    out["all_tracked_lean"][ref] = {"files": len(sources), "physical_lines": sum(
        len(git("show", ref + ":" + p).splitlines()) for p in sources)}
print(json.dumps(out, indent=2) + "\n")
