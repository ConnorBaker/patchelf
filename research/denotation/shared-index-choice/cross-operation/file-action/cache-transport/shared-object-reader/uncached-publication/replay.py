"""Rebuild the two registered-file proofs starting with the shared-reader product and research prefix."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
SHARED=HERE.parent
FILE=HERE.parents[2]
PARENT=runpy.run_path(str(SHARED/"replay.py"))
ORDERED=runpy.run_path(str(FILE/"source-proof/ordered-choices/replay.py"))
G=PARENT["G"]
ROOTS=("Patchelf.Main","SourceFile","CachePublication","Acquisition","ComparedReaders")
def delta(path):
    return json.loads(gzip.decompress(path.read_bytes()))
BASE=dict(PARENT["BEFORE"])
del BASE["ObjectRoster"]
BASE.update(delta(SHARED/"bindings-delta.json.gz"))

def materialize(product,public,work,repairs):
    up,lo=work/"proof",work/"lib"
    for n,r in BASE.items():
        src,dst=G["source"](n,public,product),G["source"](n,up,lo)
        dst.parent.mkdir(exist_ok=True,parents=True)
        for ext,sha in {".lean":r["source"],**r["facets"]}.items():
            assert G["digest"](src.with_suffix(ext))==sha,(n,ext)
            shutil.copyfile(src.with_suffix(ext),dst.with_suffix(ext))
    (work/"version").write_bytes(subprocess.check_output(["git","-C",HERE,"show","87ba100f8:version"]))
    ORDERED["sources"](work/"ordered")
    for n,p in [("SourceFile",work/"ordered/SourceFile.lean"),("ReplacementRun",FILE/"source-proof/ReplacementRun.lean")]:
        assert G["digest"](p)==ORDERED["GRAPH"][n]["source"]
        shutil.copyfile(p,up/p.name)
    subprocess.run(["patch","-s","-p1","-i",HERE/"source.patch"],cwd=up,check=True)
    if repairs:
        for patch in ["print-set/product.patch","print-set/owned-tail/product.patch"]:
            subprocess.run(["patch","-s","-p2","-i",SHARED/patch],cwd=lo,check=True)
    return up,lo

def compile_reverse(sdk,up,lo,graph):
    dirty={n for n,r in graph.items() if n not in BASE or BASE[n]["source"]!=r["source"]}
    while True:
        more=dirty|{n for n,r in graph.items() if dirty.intersection(r["imports"])}
        if more==dirty:break
        dirty=more
    env=G["environment"](sdk,up,lo)
    for n in dirty:
        for ext in graph[n]["facets"]:
            G["source"](n,up,lo).with_suffix(ext).unlink(missing_ok=True)
    def compile_(n):
        f=G["source"](n,up,lo)
        wd=lo if f.is_relative_to(lo) else up
        leaf=f.relative_to(wd)
        subprocess.run([sdk/"lean","-j1","-DwarningAsError=true","-DmaxHeartbeats=200000","-o",
                        leaf.with_suffix(".olean"),leaf],cwd=wd,env=env,check=True)
    with ThreadPoolExecutor(4) as tasks:
        while dirty:
            ready=sorted(n for n in dirty if dirty.isdisjoint(graph[n]["imports"]))
            assert ready
            list(tasks.map(compile_,ready))
            dirty.difference_update(ready)
    G["collect"].__globals__["ROOTS"]=ROOTS
    assert G["collect"](sdk,up,lo)==graph

def cases(sdk,env,work,cached):
    sys.path.insert(0,str(FILE.parent))
    from native import loader
    dest=work/"cache-free"
    historical=json.loads((FILE/"source-proof/ordered-choices/cases.json").read_text())
    current=ORDERED["exercise"](sdk,env,dest)
    assert current=={k:historical[k] for k in current}
    for n,r in current["actual_file_actions"].items():
        if r["result"].startswith("certified"):
            loader(dest/(n+".out"))
    if cached is None:
        cached=work/"with-cache"
        cached.mkdir()
        PARENT["BASE"]["base"]["regenerated"](cached)
        high=runpy.run_path(str(SHARED.parent/"roster-boundary.py"))["high_owner"]
        (cached/"high").write_bytes(high(cached/"late"))
        (cached/"high-early").write_bytes(high(cached/"early"))
    for n,r in json.loads((SHARED.parent/"selective-roster/cases.json").read_text()).items():
        src,output=cached/n,dest/(n+".cached")
        assert G["digest"](src)==r["source"]
        script=SHARED.parent/("selective-roster/SingleCase.lean" if n.startswith("high") else "source-proof/RegisteredCase.lean")
        msg=subprocess.check_output([sdk/"lean","-DwarningAsError=true","--run",script,src,output],env=env,text=True)
        assert msg.strip()==r["message"] and G["digest"](output)==r["output"] and G["digest"](src)==r["source"]
        loader(output)
    groups={"none":[dest/n for n in ["watch","strict","separate456","separate457","watch-47.out","separate457-50.out",
                                     "early.cached","late.cached","high.cached","high-early.cached"]],
            "2":[cached/"early",cached/"high-early"],"28":[cached/"late",cached/"high"]}
    for expected,paths in groups.items():
        subprocess.run([sdk/"lean","-DwarningAsError=true","--run",HERE/"Owners.lean",expected,*paths],env=env,check=True)
    print("Fourteen uncached and four cached file actions passed",flush=True)

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    for n in ("sdk","product","public"):ap.add_argument(n,type=Path)
    ap.add_argument("--cached-inputs",type=Path)
    ap.add_argument("--before-repairs",action="store_true")
    a=ap.parse_args()
    with TemporaryDirectory(prefix="registered-file-source-union-") as tmp:
        w=Path(tmp)
        up,lo=materialize(a.product.resolve(),a.public.resolve(),w,not a.before_repairs)
        graph=BASE|delta(HERE/"bindings-delta.json.gz")
        if not a.before_repairs:graph.update(delta(HERE/"repaired-delta.json.gz"))
        scope="a78" if a.before_repairs else "repaired"
        for roots,cost in json.loads((HERE/"cost.json").read_text()).items():
            assert G["counts"](graph,tuple(roots.split("+")))==cost[scope]
        sdk=a.sdk.resolve()
        compile_reverse(sdk,up,lo,graph)
        env=G["environment"](sdk,up,lo)
        audit=subprocess.check_output([sdk/"lean","-DwarningAsError=true",HERE/"Audit.lean"],cwd=up,env=env,text=True)
        assert audit==(HERE/"audit.log").read_text()
        with ThreadPoolExecutor(3) as tasks:
            jobs=[tasks.submit(subprocess.run,[sdk/"leanchecker","--fresh",n],cwd=up,env=env,check=True)
                  for n in ("SourceFile","CachePublication")]
            jobs.append(tasks.submit(cases,sdk,env,w,a.cached_inputs))
            for j in jobs:j.result()
