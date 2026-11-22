"""Rebind both Nix public theorems on the authenticated 6031 and c4 products; test their domains."""
import argparse
import concurrent.futures
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess as sp
import tempfile

from recover_sources import recover
from shadow import shadow

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[4]
HIST=next((ROOT/"research").rglob("storage-policy/prefix-publication/PrefixOriginal.lean")).parent
sha=lambda b:hashlib.sha256(b).hexdigest()
GRAPH=json.loads(gzip.decompress((HIST/"bindings.json.gz").read_bytes()))
GRAPH.update(json.loads((HIST/"improved.json").read_bytes()))


def build(d, normal, public, sdk, changed):
    d.mkdir()
    sources=recover(ROOT,HIST,d,GRAPH)
    nodes=set()
    def visit(name):
        if name not in nodes:
            nodes.add(name)
            for n in GRAPH[name]["imports"]:
                visit(n)
    visit("PrefixPublication")
    todo=set()
    for n in sorted(nodes):
        if n.startswith(("Cli.","Patchelf.")):
            continue
        p=d/(n+".lean")
        shared=public/p.name
        if shared.exists() and sha(shared.read_bytes())==GRAPH[n]["src"]:
            continue
        data=sp.run(["git","-C",ROOT,"cat-file","blob",GRAPH[n]["blob"]],capture_output=True).stdout
        if sha(data)!=GRAPH[n]["src"]:
            p0=sources/p.name
            data=(p0 if p0.exists() else HIST/p.name).read_bytes()
        assert sha(data)==GRAPH[n]["src"],n
        p.write_bytes(data)
        todo.add(n)
    if changed:
        sp.run(["patch","-s","-p1","-i",HERE/"prefix.patch"],cwd=d,check=True)
    env=os.environ|{"PATH":str(sdk)+os.pathsep+os.environ["PATH"],
                    "LEAN_PATH":os.pathsep.join(map(str,(d,public,normal)))}
    def compile_one(n):
        sp.run([sdk/"lean","-DwarningAsError=true","-j1","-o",n+".olean",n+".lean"],cwd=d,env=env,check=True)
    with concurrent.futures.ThreadPoolExecutor(4) as jobs:
        while todo:
            group=sorted(n for n in todo if not todo.intersection(GRAPH[n]["imports"]))
            assert group
            list(jobs.map(compile_one,group))
            todo.difference_update(group)
    bound=json.loads(gzip.decompress((HERE/"prefix-bindings.json.gz").read_bytes()))["trial" if changed else "parent"]
    for n,row in bound.items():
        source=d/(n+".lean")
        if not source.exists():
            source=public/(n+".lean")
        for ext,h in {".lean":row["source"],**row["facets"]}.items():
            assert sha(source.with_suffix(ext).read_bytes())==h,(n,ext)
    sp.run([sdk/"leanchecker","--fresh","PrefixPublication"],cwd=d,env=env,check=True)
    return env


def exercise(work, old_env, new_env, sdk, loader):
    gen=runpy.run_path(str(HERE.parent.parent/"reached/replay.py"))
    originals={f"{k}-{bool(e)}-{h}":src for k,e,h,src in gen["sources"](work)}
    original=originals["client.so-True-False"].read_bytes()
    for label, kind, header, before, after in [
        ("file","physical",None,"f2f47b9b","f2f47b9b"),
        ("zero","nobits",None,"ee38089a","322dfda3"),
        ("second","nobits","file","22ba8c49","b4692679")]:
        b,index=shadow(original,gen["FIX"]["sections"],kind,header=header)
        assert index==65400
        src=work/label
        src.write_bytes(b)
        for mode,env,expected in [("old",old_env,before),("c4",new_env,after)]:
            cert=work/(label+mode+".cert")
            out=work/(label+mode+".out")
            got=sp.check_output([sdk/"lean","--run",HERE/"PrefixCase.lean",src,cert],env=env,text=True)
            if mode=="old":
                assert '("original", "published", 10)' in got
            else:
                assert "original path index belongs to a declared object" in got
            sp.run([sdk/"lean","--run",work/"Main.lean","--add-rpath","x","--output",out,src],env=env,check=True)
            assert sha(out.read_bytes()).startswith(expected)
            assert mode!="old" or cert.read_bytes()==out.read_bytes()
            watched=work/(label+mode+".watched")
            if header is None:
                sp.run([sdk/"lean","--run",HERE/"Watch.lean",str(0x1ff78),"--add-rpath","x","--output",watched,src],env=env,check=True)
                assert sha(watched.read_bytes()).startswith(before)
    src=loader
    for label,text,expected in [("first","$ORIGIN/../lib","b280fccf"),("repeat","$ORIGIN/plugins","a74e2f35")]:
        dest=work/label
        sp.run([sdk/"lean","--run",work/"Main.lean","--add-rpath",text,"--output",dest,src],env=new_env,check=True)
        assert sha(dest.read_bytes()).startswith(expected)
        sp.run([sdk/"lean","--run",HIST/"PublicationCase.lean",src,text,label,dest],env=new_env,check=True)
        src=dest


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    for arg in ["old","old_public","c4","c4_public","sdk","loader"]:
        ap.add_argument(arg,type=lambda x:Path(x).resolve())
    a=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix="prefix-domain-") as name:
        w=Path(name)
        old_env=build(w/"prior",a.old,a.old_public,a.sdk,False)
        new_env=build(w/"after",a.c4,a.c4_public,a.sdk,True)
        (w/"Main.lean").write_text("import Patchelf.Main\n")
        exercise(w,old_env,new_env,a.sdk,a.loader)
