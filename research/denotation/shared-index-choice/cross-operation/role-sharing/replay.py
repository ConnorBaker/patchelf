"""Rebuild the shared keyed path reader on the 2038 structural command graph."""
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
import subprocess as sp
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
COUPLED = HERE.parents[1]/"licensed-add/uniform-dispatch/priority/field-licenses/coupled-file"
STRUCTURAL = COUPLED/"retained-objects/structural"
BASE = runpy.run_path(str(COUPLED/"replay.py"))
PARENT = json.loads(gzip.decompress((STRUCTURAL/"bindings.json.gz").read_bytes()))
EXTRA = {"ReaderEquivalence": ["Patchelf.Elf.PathSymbolNames"], "IndexedEquivalence": ["DecodeCore"]}

def module(name):
    return Path(*name.split(".")).with_suffix(".lean")

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def sources(stage, work):
    work.mkdir()
    (stage/"version").write_bytes(BASE["git"]("version"))
    BASE["sources"](work)
    runpy.run_path(str(STRUCTURAL/"materialize.py"))["upper"](work)
    for name, entry in PARENT.items():
        rel = module(name)
        dest = work/rel
        dest.parent.mkdir(exist_ok=True, parents=True)
        if name.startswith("Cli."):
            shutil.copyfile(BASE["prefix"].ROOT/"lean/.lake/packages/Cli"/rel, dest)
        elif name.startswith("Patchelf."):
            dest.write_bytes(BASE["git"]("lean/"+str(rel)))
        assert sha(dest) == entry["sha256"], name
    product = (work/module("Patchelf.Elf.PathSymbolNames")).read_text()
    previous = product[product.index("def pathNameSourceFor"):product.index("def pathNameSource :=")]
    (work/"ReaderEquivalence.lean").write_text("import Patchelf.Elf.PathSymbolNames\nopen Patchelf Elf ClassView\nnamespace ReaderComparator\n"+
        previous.replace("def pathNameSourceFor", "def previous")+(COUPLED/"shared-reader/equivalence.inc").read_text())
    old = (work/"DecodeCore.lean").read_text()
    previous = old[old.index("def coreWith"):old.index("theorem core_with")]
    (work/"IndexedEquivalence.lean").write_text("import DecodeCore\nopen Patchelf.Elf ClassView FixedOrigin.GrowingNames\nnamespace IndexedComparator\n"+
        previous.replace("def coreWith","def previous").replace("(← read.worlds)", "(← read.worlds .both)")+
        "theorem unchanged (cb v f size read) : coreWith cb v f size read=previous cb v f size read := rfl\nend IndexedComparator\n")
    sp.run(["patch","-s","-p1","-i",HERE/"reader.patch"], cwd=work, check=True)

def environment(sdk, work):
    return dict(os.environ, LEAN_PATH=str(work), PATH=f"{sdk}:{os.environ['PATH']}")

def checked(sdk, work, *args):
    return sp.check_output(args, env=environment(sdk,work), cwd=work, text=True)

def bind(sdk, work, compile_all):
    imports = {n:row["imports"] for n,row in PARENT.items()} | EXTRA
    def build(n):
        rel = module(n)
        opt = "-DElab.async=false" if n in {"Joined","ReaderEquivalence"} else "-j1"
        checked(sdk,work,sdk/"lean","-DwarningAsError=true",opt,"-o",rel.with_suffix(".olean"),rel)
    def binding(n):
        rel = module(n)
        f = work/rel
        deps = []
        for path in checked(sdk,work,sdk/"lean","--deps",rel).splitlines():
            p = Path(path)
            if p.is_relative_to(work):
                deps.append(".".join(p.relative_to(work).with_suffix("").parts))
        assert sorted(set(deps)) == sorted(imports[n]), n
        return {"sha256":sha(f),"lines":len(f.read_bytes().splitlines()),"imports":sorted(set(deps)),
                "facets":{e:sha(f.with_suffix(e)) for e in [".olean",".olean.private",".olean.server",".ir"] if f.with_suffix(e).is_file()}}
    with ThreadPoolExecutor(6) as pool:
        if compile_all:
            todo = set(imports)
            while todo:
                batch = sorted(n for n in todo if not todo.intersection(imports[n]))
                assert batch
                list(pool.map(build,batch))
                todo.difference_update(batch)
        graph = dict(zip(imports,pool.map(binding,imports)))
    changed = {n for n in PARENT if graph[n]["sha256"]!=PARENT[n]["sha256"]}
    while more := {n for n in PARENT if changed.intersection(imports[n])} - changed:
        changed.update(more)
    for n in PARENT.keys()-changed:
        assert graph[n]==PARENT[n], n
    return graph

def cost(graph, *roots):
    seen = set()
    def visit(n):
        if n in seen: return
        seen.add(n)
        for k in graph[n]["imports"]: visit(k)
    for r in roots: visit(r)
    return [len(seen),sum(graph[n]["lines"] for n in seen),sum(len(graph[n]["imports"]) for n in seen)]

def controls(sdk, work, stage):
    shared = runpy.run_path(str(COUPLED/"shared-reader/replay.py"))
    shared["controls"](sdk,work,environment(sdk,work),stage)
    original = stage/"128-1.src"
    out = stage/"128-1.out"
    data = out.read_bytes()
    sht = struct.unpack_from("<Q",data,40)[0]
    num = struct.unpack_from("<H",data,60)[0]
    def section(kind):
        head, = [sht+i*64 for i in range(num) if struct.unpack_from("<I",data,sht+i*64+4)[0]==kind]
        return struct.unpack_from("<QQ",data,head+24)
    sym,_ = section(11)
    changed = bytearray(data)
    changed[sym+48:sym+52] = data[sym+72:sym+76]
    other = stage/"other-name"
    other.write_bytes(changed)
    results = {sha(f):checked(sdk,work,sdk/"lean","--run",work/"NameControl.lean",original,f).strip() for f in [out,other]}
    assert results==json.loads((STRUCTURAL/"checked.json").read_text())["changedSymbol"]
    start,size = section(6)
    rows = {}
    for p in range(start,start+size,16):
        tag = struct.unpack_from("<Q",data,p)[0]
        if tag==0: break
        rows[tag]=p
    cases = {}
    for name,path,stride in [("genuine",False,False),("changed-path",True,False),("invalid-stride",False,True),("both",True,True)]:
        src = bytearray(data)
        if path: struct.pack_into("<Q",src,rows[29],15)
        if stride: struct.pack_into("<Q",src,rows[11]+8,25)
        f = stage/name
        f.write_bytes(src)
        cases[name] = [sha(f), checked(sdk,work,sdk/"lean","-DwarningAsError=true","--run",HERE/"GuardOrder.lean",original,f).strip()]
    return cases

def verify(sdk, work, stage, build=True, record=False):
    graph = bind(sdk,work,build)
    for n in ["Joined","ReaderEquivalence","IndexedEquivalence"]:
        checked(sdk,work,sdk/"leanchecker","--fresh",n)
    audit = checked(sdk,work,sdk/"lean","-DwarningAsError=true",HERE/"Audit.lean").strip()
    roots = {"Main":["Patchelf.Main"], "Nix":["Patchelf.Main","PrefixPublication"],
             "both":["Patchelf.Main","Joined"],"bothAndMigration":["Patchelf.Main","Joined",*EXTRA]}
    stats = {n:cost(graph,*rs) for n,rs in roots.items()}
    report = {"selected":"2038804beea91f6c1f9e1d9e646a4bfb59250396","prior":{n:cost(PARENT,*rs) for n,rs in roots.items() if n!="bothAndMigration"},
              "shared":stats,"declarationAudit":audit,"errorOrder":controls(sdk,work,stage)}
    if record:
        (HERE/"bindings.json.gz").write_bytes(gzip.compress(json.dumps(graph,sort_keys=True,separators=(",",":")).encode(),mtime=0))
        (HERE/"results.json").write_text(json.dumps(report,indent=2)+"\n")
    else:
        assert graph==json.loads(gzip.decompress((HERE/"bindings.json.gz").read_bytes()))
        assert report==json.loads((HERE/"results.json").read_bytes())
    print(json.dumps(report,indent=2))

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sdk",type=Path)
    args=parser.parse_args()
    with TemporaryDirectory(prefix="elf-keyed-name-reader-") as tmp:
        stage=Path(tmp)
        work=stage/"work"
        sources(stage,work)
        verify(args.sdk.resolve(),work,stage)
