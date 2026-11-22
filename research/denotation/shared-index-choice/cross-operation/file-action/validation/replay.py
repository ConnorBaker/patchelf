"""Verify the source, all transitive project bindings and the reached sparse-word controls."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory
from materialize import HERE, EXTRAS, ORDER, extras, sources

PARENT = runpy.run_path(str(HERE.parent/"replay.py"))
BASE = json.loads(gzip.decompress((HERE.parent/"bindings.json.gz").read_bytes()))
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def binding(name, path, roots, sdk, env):
    row = {"source":sha(path),"lines":len(path.read_bytes().splitlines()),"imports":[],"facets":{}}
    args = [sdk/"lean","--deps",path]
    for line in subprocess.check_output(args,env=env,text=True).splitlines():
        dep = Path(line)
        for root in roots:
            if dep.is_relative_to(root):
                row["imports"].append(".".join(dep.relative_to(root).with_suffix("").parts))
                break
    row["imports"].sort()
    for suffix in [".olean",".olean.private",".olean.server",".ir"]:
        f = path.with_suffix(suffix)
        if f.exists():
            row["facets"][suffix]=sha(f)
    assert ".olean" in row["facets"], name
    return row

def capture(sdk, upper, product):
    roots = (upper,product)
    runenv = dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,roots)))
    names = dict(BASE)
    for m in EXTRAS:
        names[m.replace("/",".")] = binding(m,product/(m+".lean"),roots,sdk,runenv)
    for m in ORDER:
        names[m] = binding(m,upper/f"{m}.lean",roots,sdk,runenv)
    def closure(starts):
        todo,seen = list(starts),set()
        while todo:
            n = todo.pop()
            if n not in seen:
                seen.add(n)
                todo.extend(names[n]["imports"])
        for n in seen:
            if n not in BASE: continue
            f=product/PARENT["module"](n)
            assert sha(f)==BASE[n]["source"] and all(sha(f.with_suffix(s))==v for s,v in BASE[n]["facets"].items()),n
        return sorted(seen)
    sets = {k:closure(v) for k,v in {
        "WordSource":["WordSource"],"ordinary product":["Patchelf.Main"],
        "ordinary product plus proof":["Patchelf.Main","WordSource"],
    }.items()}
    keep=set(sets["ordinary product plus proof"])
    return {"modules":{n:names[n] for n in sorted(keep)},
            "costs":{k:[len(s),sum(names[n]["lines"] for n in s),sum(len(names[n]["imports"]) for n in s)]
                     for k,s in sets.items()}}

def execute(sdk, upper, product, cases):
    env = dict(os.environ,LEAN_PATH=f"{upper}:{product}",PATH=f"{sdk}:{os.environ['PATH']}")
    def run(cmd,cwd,**kw):
        return subprocess.run(cmd,cwd=cwd,env=env,check=True,**kw)
    for name in EXTRAS:
        run([sdk/"lean","-DwarningAsError=true","-o",name+".olean",name+".lean"],product)
    for name in ORDER:
        run([sdk/"lean","-DwarningAsError=true","-o",name+".olean",name+".lean"],upper)
    expected = json.loads(gzip.decompress((HERE/"bindings.json.gz").read_bytes()))
    actual = capture(sdk,upper,product)
    assert actual==expected, "binding mismatch"
    run([sdk/"leanchecker","--fresh","WordSource"],upper)
    run([sdk/"lean","-DwarningAsError=true","Audit.lean"],upper)
    from native import fixtures
    repo=Path(subprocess.check_output(["git","-C",HERE,"rev-parse","--show-toplevel"],text=True).strip())
    cases.mkdir()
    fixtures(repo,cases)
    for n in (456,457,469):
        data=bytearray((cases/"watch").read_bytes())
        sht=struct.unpack_from("<Q",data,40)[0]
        struct.pack_into("<Q",data,sht+5*64+32,n)
        data[0x1000+n-1]=0
        (cases/f"watch{n}").write_bytes(data)
    labels=["watch","watch456","watch457","watch469"]
    trace=run([sdk/"lean","--run","Probe.lean",*[cases/n for n in labels]],upper,
              capture_output=True,text=True).stdout.replace(str(cases)+"/","")
    assert trace==(HERE/"probe.log").read_text(),trace
    print(trace,actual["costs"],sep="\n")

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("sdk",type=Path)
    parser.add_argument("--donor",type=Path,help="existing frozen file-action product source and interfaces")
    args=parser.parse_args()
    with TemporaryDirectory(prefix="needed-word-law-") as tmp:
        root=Path(tmp)
        product,upper=root/"product",root/"proof"
        if args.donor:
            shutil.copytree(args.donor,product)
        else:
            PARENT["sources"](product)
            PARENT["bindings"](args.sdk,product,True)
        sources(upper)
        extras(product)
        execute(args.sdk,upper,product,root/"cases")
