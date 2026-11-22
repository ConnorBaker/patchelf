"""Measure the matched module cones from real compiler dependencies and exact source bytes."""
from pathlib import Path
import gzip
import hashlib
import json
import os
import subprocess

sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
facets = [".olean",".olean.private",".olean.server",".ir"]

def closure(modules,roots):
    visited=set()
    def visit(n):
        if n in visited: return
        visited.add(n)
        for k in modules[n]["direct"]: visit(k)
    for n in roots: visit(n)
    return visited

def affected(modules):
    result={"Patchelf.Elf.MappedPathSet","Patchelf.CLI.Flags"}
    while True:
        visible={k for k,v in modules.items() if result.intersection(v["direct"])}
        if visible <= result: return result
        result.update(visible)

def record(sdk,product,upper,baseline):
    normal=baseline["modules"]
    delta={}
    env=os.environ|{"PATH":str(sdk)+os.pathsep+os.environ["PATH"],"LEAN_PATH":str(upper)+os.pathsep+str(product)}
    observers=["StoredEvidence","StoredPolicy","TrailerTransport","RestoreStored","StoredOriginal",
               "PublicationProjection","DataRoles","StoredFile","CleanupSource","GrowingLayout","SourceLayout","FirstCandidate"]
    def one(n,root):
        f=Path(*n.split(".")).with_suffix(".lean")
        child=subprocess.check_output([sdk/"lean","--deps",f],cwd=root,env=env,text=True).splitlines()
        deps=[]
        for x in map(Path,child):
            for parent in [product,upper]:
                if x.is_relative_to(parent):
                    deps.append(".".join(x.relative_to(parent).with_suffix("").parts));break
        path=root/f
        return {"source":sha(path),"physical":len(path.read_text().splitlines()),"direct":sorted(set(deps)),
                "facets":{ext:sha(path.with_suffix(ext)) for ext in facets if path.with_suffix(ext).is_file()}}
    for n in sorted(affected(normal)):
        delta[n]=one(n,product)
        assert delta[n]["direct"]==sorted(set(normal[n]["direct"])),n
    for n in observers: delta[n]=one(n,upper)
    allmods=normal|delta
    cost={}
    for n in ["Patchelf.Main","Patchelf.CLI.Flags","StoredPolicy","StoredOriginal","StoredFile","FirstCandidate"]:
        c=closure(allmods,[n])
        cost[n]={"modules":len(c),"physical":sum(allmods[k]["physical"] for k in c),
                 "research":sum(allmods[k]["physical"] for k in c if k not in normal)}
    return {"bindings":delta,"cost":cost}
