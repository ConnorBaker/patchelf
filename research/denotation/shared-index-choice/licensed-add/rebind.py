"""Rebuild the complete source reverse on a verified, already-compiled a2d8 parent."""
import argparse
import concurrent.futures
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess as sp

HERE = Path(__file__).resolve().parent
RESEARCH = next(p for p in HERE.parents if p.name == "research")
ROOT = RESEARCH.parent
sha = lambda b: hashlib.sha256(b).hexdigest()


def rebind(base, old_public, stage, sdk):
    stage.mkdir(exist_ok=False,parents=True)
    Lib = stage/"lib"
    bindings = json.load(gzip.open(HERE/"bindings.json.gz"))
    graph = bindings["graph"]
    old = json.load(gzip.open(next(RESEARCH.rglob("restored-public/bindings.json.gz"))))
    assert old["product"] == bindings["parent"]
    parent = old["graph"]
    (stage/"version").write_bytes(sp.check_output(["git","-C",ROOT,"show",bindings["product"]+":version"]))
    affected = {k for k in graph if graph[k]["source"] != parent[k]["source"]}
    while (more := affected | {k for k in graph if affected.intersection(graph[k]["direct"])}) != affected:
        affected = more
    assert len(affected) == 66
    for k,row in graph.items():
        normal = k.startswith(("Patchelf.","Cli."))
        path = Path(*k.split("."))
        oldpath = (base if normal else old_public)/path
        dest = Lib/path
        dest.parent.mkdir(parents=True,exist_ok=True)
        for suffix,h in {".lean":parent[k]["source"],**parent[k]["facets"]}.items():
            source = oldpath.with_suffix(suffix)
            data = source.read_bytes()
            assert sha(data) == h,(k,suffix)
            if suffix == ".lean":
                if normal and parent[k]["source"] != row["source"]:
                    data = sp.check_output(["git","-C",ROOT,"show",bindings["product"]+":lean/"+str(path)+suffix])
                dest.with_suffix(suffix).write_bytes(data)
            elif k not in affected:
                shutil.copyfile(source,dest.with_suffix(suffix))
    sp.run(["patch","-s","-p1","-i",HERE/"public.patch"],cwd=Lib,check=True)
    env = os.environ | {"LEAN_PATH":str(Lib),"PATH":str(sdk)+os.pathsep+os.environ["PATH"]}
    def build(k):
        f = Path(*k.split("."))
        sp.run([sdk/"lean","-j1","-DwarningAsError=true","-o",f.with_suffix(".olean"),f.with_suffix(".lean")],
               env=env,cwd=Lib,check=True)
    todo = set(affected)
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        while todo:
            ready = [k for k in sorted(todo) if not todo.intersection(graph[k]["direct"])]
            assert ready
            list(pool.map(build,ready))
            todo.difference_update(ready)
    for k,row in graph.items():
        p=Lib.joinpath(*k.split("."))
        for ext,h in {".lean":row["source"],**row["facets"]}.items():
            assert sha(p.with_suffix(ext).read_bytes())==h,(k,ext)
    print("Verified all 220 compiled source and compiler facet sets.")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for key in ["base","old_public","new_output","sdk"]:p.add_argument(key,type=lambda x: Path(x).resolve())
    args=p.parse_args()
    rebind(args.base,args.old_public,args.new_output,args.sdk)
