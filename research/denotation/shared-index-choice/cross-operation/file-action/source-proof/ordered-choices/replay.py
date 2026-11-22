"""Replay ordered source assignment and the registered file action on 4.29.1."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
PUBLIC=HERE.parent
CUT=runpy.run_path(str(PUBLIC/"reader-import/replay.py"))
BASE,WORD=CUT["base"],CUT["word"]
OLD=CUT["original"] | json.loads((PUBLIC/"reader-import/joined.json").read_bytes())["reverse"]
DELTA=json.loads((HERE/"bindings.json").read_bytes())
GRAPH=OLD|DELTA["reverse"]
OWN=("OrderedOffers","SourceFile")
path,sha=CUT["path"],CUT["digest"]

def cone(g,roots):
    todo,seen=list(roots),set()
    while todo:
        n=todo.pop()
        if n not in seen:
            seen.add(n)
            todo.extend(g[n]["imports"])
    return seen

def apply(folder,patch):
    subprocess.run(["patch","-s","-p1","-i",patch],cwd=folder,check=True)

def sources(d):
    d.mkdir()
    shutil.copyfile(HERE/"OrderedOffers.lean",d/"OrderedOffers.lean")
    shutil.copyfile(PUBLIC/"SourceFile.lean",d/"SourceFile.lean")
    apply(d,HERE/"source.patch")

def compile(sdk,env,d,n):
    f=path(n)
    subprocess.run([sdk/"lean","-j1","-DwarningAsError=true","-o",f.with_suffix(".olean"),f],cwd=d,env=env,check=True)

def bootstrap(sdk,product,stage):
    lo,up=stage/"lib",stage/"historical"
    for n in BASE["BASE"]:
        CUT["copy_module"](product,lo,n)
    BASE["materialize"](up)
    BASE["WIRE"]["extras"](lo)
    apply(up,PUBLIC/"reader-import/frame.patch")
    shutil.copyfile(PUBLIC/"reader-import/DynamicReadCongr.lean",lo/path(CUT["congr"]))
    WORD["install"](up)
    todo=cone(GRAPH,["SourceFile"])-set(BASE["BASE"])-set(OWN)
    env=BASE["shell"](sdk,up,lo)
    while todo:
        ready=sorted(n for n in todo if not todo.intersection(GRAPH[n]["imports"]))
        assert ready
        for n in ready:
            compile(sdk,env,lo if n in [*BASE["EXTRA"],CUT["congr"]] else up,n)
        todo.difference_update(ready)
    return [up,lo]

def verify(sdk,tiers,upper):
    sources(upper)
    roots=[upper,*tiers]
    env=dict(os.environ,PATH=f"{sdk}:{os.environ['PATH']}",LEAN_PATH=os.pathsep.join(map(str,roots)))
    for n in OWN:
        compile(sdk,env,upper,n)
    seen=cone(GRAPH,["Patchelf.Main","SourceFile"])
    def check(n):
        f=path(n)
        d=next(d for d in roots if (d/f.with_suffix(".olean")).is_file())
        r=GRAPH[n]
        assert sha(d/f)==r["source"] and all(sha((d/f).with_suffix(x))==v for x,v in r["facets"].items()),n
        deps=subprocess.check_output([sdk/"lean","--deps",d/f],env=env,text=True).splitlines()
        imports=[str(Path(p).relative_to(t).with_suffix("")).replace("/",".") for p in deps for t in roots if Path(p).is_relative_to(t)]
        assert set(imports)==set(r["imports"]),n
        return len(imports)
    with ThreadPoolExecutor(4) as pool:
        assert sum(pool.map(check,sorted(seen)))==397
    for key,values in DELTA["cones"].items():
        for label,g in [("original",CUT["original"]),("strong",OLD),("ordered",GRAPH)]:
            s=cone(g,key.split(" + "))
            assert [len(s),sum(g[n]["lines"] for n in s),sum(len(set(g[n]["imports"])) for n in s)]==values[label]
    subprocess.run([sdk/"leanchecker","--fresh","SourceFile"],cwd=upper,env=env,check=True)
    audit=subprocess.check_output([sdk/"lean","-DwarningAsError=true","--run",HERE/"Audit.lean"],cwd=upper,env=env,text=True).strip()
    return env,audit

def exercise(sdk,env,d):
    from native import fixtures
    d.mkdir()
    fixtures(BASE["REPO"],d)
    raw=(d/"watch").read_bytes()
    named=runpy.run_path(str(PUBLIC.parent/"named-bound.py"))
    for i in (456,457,469):
        b=bytearray(raw)
        s=struct.unpack_from("<Q",b,40)[0]
        struct.pack_into("<Q",b,s+5*64+32,i)
        b[4096+i-1]=0
        (d/f"watch{i}").write_bytes(b)
        if i!=469:
            (d/f"separate{i}").write_bytes(named["separated"](raw,i))
    def run(script,*args):
        return subprocess.check_output([sdk/"lean","-j1","-DwarningAsError=true","--run",HERE/script,*args],cwd=d,env=env,text=True).strip()
    obs={n:run("OffersCase.lean",d/n).splitlines() for n in ["watch","strict","separate456","separate457"]}
    cases={}
    for name,ids,code in [
        ("watch",[47],224),("watch",[50],456),("watch",[47,50],456),("watch",[50,47],456),("watch",[50,50],456),
        ("strict",[47],224),("strict",[50],None),("strict",[47,50],None),("watch",[999],None),
        ("watch456",[47,50],None),("watch457",[47,50],None),("watch469",[47,50],456),
        ("separate456",[50],None),("separate457",[50],456),
    ]:
        key=name+"-"+",".join(map(str,ids))
        src,out=d/name,d/(key+".out")
        before=src.read_bytes()
        out.write_bytes(b"KEEP")
        stmt=run("OrderedCase.lean",src,out,str(code) if code else "none",*map(str,ids))
        expected=bytearray(before) if code else bytearray(b"KEEP")
        if code:
            struct.pack_into("<Q",expected,64976,code)
        assert src.read_bytes()==before and out.read_bytes()==expected,key
        cases[key]={"source":sha(src),"output":sha(out),"result":stmt}
    return {"input_observations":obs,"actual_file_actions":cases}

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("sdk",type=Path)
    g=p.add_mutually_exclusive_group(required=True)
    g.add_argument("--product",type=Path,help="compiled 879f38674 normal file-action product")
    g.add_argument("--tiers",nargs="+",type=Path,help="strong reader-import proof and product tiers in importer order")
    args=p.parse_args()
    sdk=args.sdk.resolve()
    with TemporaryDirectory(prefix="patchelf-ordered-enrollment-") as tmp:
        d=Path(tmp)
        tiers=[t.resolve() for t in args.tiers] if args.tiers else bootstrap(sdk,args.product.resolve(),d)
        env,audit=verify(sdk,tiers,d/"upper")
        result=exercise(sdk,env,d/"cases")|{"owned_audit":audit}
        assert result==json.loads((HERE/"cases.json").read_bytes())
        print(audit)
        print(len(result["actual_file_actions"]),"matched file actions")
