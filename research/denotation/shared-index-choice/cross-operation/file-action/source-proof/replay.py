"""Recheck the conditional file action with an authenticated, already-compiled file-action product."""
import argparse
from concurrent.futures import ThreadPoolExecutor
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

HERE = Path(__file__).resolve().parent
FILE = HERE.parent
PRIOR = runpy.run_path(str(FILE / "replay.py"))
WIRE = runpy.run_path(str(FILE / "validation/materialize.py"))
OBJECT = runpy.run_path(str(FILE / "occurrence-frame/replay.py"))
REPO = OBJECT["REPO"]
BASE = json.loads(gzip.decompress((FILE/"bindings.json.gz").read_bytes()))
EXTRA = [s.replace("/",".") for s in WIRE["EXTRAS"]]
SHARED = ["Published","SourceOffers","CaseRestore",*OBJECT["NAMES"],*WIRE["ORDER"]]
LOCAL = ["BarePublication","Selected","FileEntry","ExactFramed","SparseOffers","BareStep","BareActions",
         "ReplacementRun","Hole","BodyResult","SourceFile"]
ORDER = [*SHARED,*LOCAL]

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def materialize(up):
    up.mkdir(exist_ok=True)
    WIRE["sources"](up)
    OBJECT["sources"](up)
    shutil.copyfile(FILE.parent/"Published.lean",up/"Published.lean")
    inputs = {
        "SourceOffers": (FILE.parent/"SourceOffers.lean","private theorem offered_claim","theorem offered_claim"),
        "CaseRestore": (REPO/"research/denotation/page-tail/typed/product-case77/one-byte-restore/CaseRestore.lean",
                        "private theorem equalCopy","theorem equalCopy"),
    }
    for module,(f,old,new) in inputs.items():
        s=f.read_text()
        assert s.count(old)==1
        (up/(module+".lean")).write_text(s.replace(old,new))
    for module in [*LOCAL,"ProveCase"]:
        shutil.copyfile(HERE/(module+".lean"),up/(module+".lean"))

def shell(sdk,up,lo):
    return dict(os.environ,PATH=f"{sdk}:{os.environ['PATH']}",LEAN_PATH=f"{up}:{lo}")

def capture(sdk,up,lo):
    env=shell(sdk,up,lo)
    def row(name):
        root=lo if name in EXTRA else up
        src=root/PRIOR["module"](name)
        deps=[]
        for line in subprocess.check_output([sdk/"lean","--deps",src],cwd=root,env=env,text=True).splitlines():
            p=Path(line)
            for prefix in sorted((lo,up),key=lambda p:len(p.parts),reverse=True):
                if p.is_relative_to(prefix):
                    deps.append(".".join(p.relative_to(prefix).with_suffix("").parts))
                    break
        facets={s:digest(src.with_suffix(s)) for s in [".olean",".olean.private",".olean.server",".ir"] if src.with_suffix(s).is_file()}
        assert ".olean" in facets
        return dict(source=digest(src),facets=facets,imports=sorted(deps),lines=len(src.read_bytes().splitlines()))
    def check_product(n):
        src=lo/PRIOR["module"](n)
        r=BASE[n]
        assert digest(src)==r["source"] and all(digest(src.with_suffix(s))==v for s,v in r["facets"].items()),n
    allrows=dict(BASE)
    with ThreadPoolExecutor(6) as pool:
        list(pool.map(check_product,BASE))
        additions=[*EXTRA,*ORDER]
        allrows.update(zip(additions,pool.map(row,additions)))
    def cone(roots):
        seen=set()
        def visit(n):
            if n in seen: return
            seen.add(n)
            for dep in allrows[n]["imports"]: visit(dep)
        for r in roots: visit(r)
        return sorted(seen)
    sets={"ordinary product":["Patchelf.Main"],"predicate and original public callback":["Patchelf.Main","SourceOffers"],
          "source file action":["SourceFile"],"ordinary product and source file action":["Patchelf.Main","SourceFile"]}
    costs={}
    for label,roots in sets.items():
        members=cone(roots)
        costs[label]=[len(members),sum(allrows[n]["lines"] for n in members),sum(len(allrows[n]["imports"]) for n in members)]
    assert len(cone(["Patchelf.Main","SourceFile"]))==len(allrows)
    return {"costs":costs,"modules":allrows}

def build(sdk,up,lo):
    materialize(up)
    WIRE["extras"](lo)
    env=shell(sdk,up,lo)
    for name in [*EXTRA,*ORDER]:
        root=lo if name in EXTRA else up
        f=PRIOR["module"](name)
        subprocess.run([sdk/"lean","-j1","-DwarningAsError=true","-o",f.with_suffix(".olean"),f],cwd=root,env=env,check=True)

def cases(sdk,up,lo,path):
    from native import fixtures
    fixtures(REPO,path)
    for n in [456,457,469]:
        b=bytearray((path/"watch").read_bytes())
        sht=struct.unpack_from("<Q",b,40)[0]
        struct.pack_into("<Q",b,sht+5*64+32,n)
        b[4096+n-1]=0
        (path/f"watch{n}").write_bytes(b)
    env=shell(sdk,up,lo)
    results={}
    for name in ["watch","watch456","watch457","watch469","strict"]:
        src=path/name
        out=path/(name+".certified")
        run=subprocess.run([sdk/"lean","-j1","-DwarningAsError=true","--run",up/"ProveCase.lean",src,out],
                           cwd=up,env=env,capture_output=True,text=True)
        results[name]={"source":digest(src),"exit":run.returncode,"message":(run.stdout+run.stderr).strip(),
                       "output":digest(out) if out.exists() else None}
    return results

def individual(sdk,up,lo,work):
    audit=(HERE/"Audit.lean").read_text()
    start=audit.index(" in [")
    end=audit.index("] do",start)
    work.mkdir(exist_ok=True)
    def one(mod):
        script=work/(mod+".audit.lean")
        source=(audit[:start]+" in ["+chr(96)+mod+audit[end:]).replace("import SourceFile","import "+mod)
        script.write_text(source)
        result=subprocess.check_output([sdk/"lean","-j1","-DwarningAsError=true",script],cwd=up,env=shell(sdk,up,lo),text=True)
        assert not result.startswith(mod+" 0 declarations"),result
        return result.strip()
    with ThreadPoolExecutor(3) as workers:
        return list(workers.map(one,ORDER))

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sdk",type=Path)
    parser.add_argument("--product",type=Path,required=True,help="verified 879f38674 file-action product. Copies by value before adding proof modules")
    args=parser.parse_args()
    sdk=args.sdk.resolve()
    with TemporaryDirectory(prefix="enrolled-source-proof-") as work:
        stage=Path(work)
        lo=stage/"lib"; up=stage/"proof"
        shutil.copytree(args.product.resolve(),lo)
        build(sdk,up,lo)
        receipt=json.loads(gzip.decompress((HERE/"bindings.json.gz").read_bytes()))
        assert receipt==capture(sdk,up,lo),"source/facet/import or cost mismatch"
        env=shell(sdk,up,lo)
        subprocess.run([sdk/"leanchecker","--fresh","SourceFile"],cwd=up,env=env,check=True)
        audit=subprocess.check_output([sdk/"lean","-j1","-DwarningAsError=true",HERE/"Audit.lean"],cwd=up,env=env,text=True)
        assert audit==(HERE/"audit.log").read_text()
        assert individual(sdk,up,lo,stage/"audits")==json.loads((HERE/"individual.json").read_text())
        p=stage/"cases"
        p.mkdir()
        checks=cases(sdk,up,lo,p)
        assert checks==json.loads((HERE/"cases.json").read_text()),checks
        print(json.dumps({"costs":receipt["costs"],"cases":checks},indent=2))

if __name__=="__main__":
    main()
