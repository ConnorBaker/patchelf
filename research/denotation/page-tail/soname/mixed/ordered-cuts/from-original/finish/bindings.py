"""Resolve every direct project import and hash the bytecode actually used by this comparison."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess

FACETS = (".olean", ".olean.private", ".olean.server", ".ir")

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def inventory(sdk, prefixes, normal):
    env = os.environ | {"LEAN_PATH": os.pathsep.join(map(str, prefixes))}
    modules = {}
    def visit(n):
        if n in modules:
            return
        rel = Path(*n.split(".")).with_suffix(".lean")
        base = next(p for p in prefixes if (p/rel.with_suffix(".olean")).is_file())
        source = base/rel
        deps = []
        for name in subprocess.check_output([sdk/"lean","--deps",rel],cwd=base,env=env,text=True).splitlines():
            f = Path(name)
            p = next((p for p in prefixes if f.is_relative_to(p)), None)
            if p is not None:
                deps.append(".".join(f.relative_to(p).with_suffix("").parts))
            else:
                assert f.is_relative_to(sdk.parent/"lib/lean"), f
        text = source.read_bytes().splitlines()
        facets = {x:digest(source.with_suffix(x)) for x in FACETS if source.with_suffix(x).is_file()}
        row = {"source":digest(source),"facets":facets,"direct":deps,"lines":len(text),
               "nonblank":sum(bool(s.strip()) for s in text)}
        if n in normal:
            certified = normal[n]
            assert certified["sourceSHA"]==row["source"] and certified["facets"]==facets, n
            assert sorted(certified["direct"])==sorted(set(deps)),(n,deps,certified["direct"])
        modules[n]=row
        for dep in deps:
            visit(dep)
    costs = {}
    roots = {"baseline_finish":["CutFinish"],"supported_finish":["SupportedFinish"],
             "old_with_cut":["Registered","CutFinish"],"supported_with_cut":["Registered","SupportedFinish"],
             "old_with_cleanup":["Registered","CutFinish","CleanupWords"],
             "supported_with_cleanup":["Registered","SupportedFinish","CleanupWords"]}
    for label, names in roots.items():
        reached = set()
        def reach(n):
            if n in reached:return
            visit(n)
            reached.add(n)
            for d in modules[n]["direct"]:reach(d)
        for n in names:reach(n)
        costs[label] = {"roots":names,"modules":len(reached),"lines":sum(modules[n]["lines"] for n in reached),
                        "nonblank":sum(modules[n]["nonblank"] for n in reached),
                        "edges":sum(len(modules[n]["direct"]) for n in reached)}
    return {"sdk":digest(sdk/"lean"),"modules":dict(sorted(modules.items())),"costs":costs}
