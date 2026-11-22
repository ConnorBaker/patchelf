"""Rebind the programmatic package file action on the frozen 87ba product and word proposal."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
PRIOR = runpy.run_path(str(HERE.parent/"replay.py"))
NATIVE = json.loads(gzip.decompress(PRIOR["LEDGER"].read_bytes()))["modules"]
TRIAL = json.loads(gzip.decompress((HERE.parent/"bindings.json.gz").read_bytes()))["trial"]
READER = "Patchelf.Elf.PackageObjectReads"
IMPORTS = {n:list(r["direct"]) for n,r in NATIVE.items()}
IMPORTS[READER] = ["Patchelf.Elf.ClassCacheNotes","Patchelf.Elf.ClassObjects"]
IMPORTS["Patchelf.CLI.Flags"] = sorted(IMPORTS["Patchelf.CLI.Flags"]+[READER])

def module(name):
    return Path(*name.split(".")).with_suffix(".lean")

def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()

def sources(work):
    repo=Path(subprocess.check_output(["git","-C",HERE,"rev-parse","--show-toplevel"],text=True).strip())
    work.mkdir()
    def get(path):
        return subprocess.check_output(["git","-C",repo,"show",PRIOR["REV"]+":"+path])
    (work.parent/"version").write_bytes(get("version"))
    for name,row in NATIVE.items():
        f=work/module(name)
        f.parent.mkdir(exist_ok=True,parents=True)
        if name.startswith("Cli."): shutil.copyfile(repo/"lean"/row["source"],f)
        else: f.write_bytes(get("lean/"+row["source"]))
        assert digest(f)==row["sourceSHA"], name
    for patch in [HERE.parent/"proposal.patch",HERE/"file.patch"]:
        subprocess.run(["patch","-s","-p1","-i",patch],cwd=work,check=True)
    shutil.copyfile(HERE/"PackageObjectReads.lean",work/module(READER))

def env(sdk,work):
    return dict(os.environ,PATH=f"{sdk}:{os.environ['PATH']}",LEAN_PATH=str(work))

def bindings(sdk,work,build):
    def execute(args):
        return subprocess.check_output(args,cwd=work,env=env(sdk,work),text=True)
    def compile_one(name):
        src=module(name)
        args=[]
        if TRIAL.get(name,{}).get("packageSetup"):
            setup=work/(name+".json")
            setup.write_text(json.dumps(NATIVE[name]["setup"]))
            args=["--setup",setup]
        execute([sdk/"lean","-j1","-DwarningAsError=true",*args,"-o",src.with_suffix(".olean"),src])
    def check(name):
        f=work/module(name)
        actual=set()
        for s in execute([sdk/"lean","--deps",module(name)]).splitlines():
            p=Path(s)
            if p.is_relative_to(work): actual.add(".".join(p.relative_to(work).with_suffix("").parts))
        assert actual==set(IMPORTS[name]), (name,actual,IMPORTS[name])
        facets={ext:digest(f.with_suffix(ext)) for ext in [".olean",".olean.private",".olean.server",".ir"] if f.with_suffix(ext).is_file()}
        if name in TRIAL:
            assert digest(f)==TRIAL[name]["source"] and facets==TRIAL[name]["facets"], name
        return {"source":digest(f),"lines":len(f.read_bytes().splitlines()),"imports":sorted(actual),"facets":facets}
    with ThreadPoolExecutor(6) as pool:
        if build:
            todo=set(IMPORTS)
            while todo:
                batch=sorted(n for n in todo if not todo.intersection(IMPORTS[n]))
                assert batch
                list(pool.map(compile_one,batch))
                todo.difference_update(batch)
        return dict(zip(IMPORTS,pool.map(check,IMPORTS)))

def review(sdk,work,stage):
    # The genuine normal CLI and subject are rebuilt by the same historical fixture recipe.
    repo=Path(subprocess.check_output(["git","-C",HERE,"rev-parse","--show-toplevel"],text=True).strip())
    from native import fixtures
    from cases import NEEDED_WORD,PATH_WORD
    data=stage/"cases"
    data.mkdir()
    fixtures(repo,data)
    runenv=env(sdk,work)
    actions=["--replace-needed","libboth.so","libboth.so:x","--replace-needed","libother.so","libother.so:x"]
    report={}
    plain = data/"Main.lean"
    plain.write_text("import Patchelf.Main\n")
    for key,name,ids,operation,word,candidate in [
        ("path","watch",[],["--add-rpath","x"],PATH_WORD,456),
        ("plain","watch",[],actions,NEEDED_WORD,224),
        ("enrolled","watch",["25:47","25:50"],actions,NEEDED_WORD,456),
        ("split","split",["25:47","25:50"],actions,NEEDED_WORD,None),
        ("no-offer","strict",["25:47","25:50"],actions,NEEDED_WORD,None),
        ("missing","watch",["25:999"],actions,NEEDED_WORD,None),
        ("unhandled","watch",["25:50"],["--add-rpath","x"],PATH_WORD,None),
    ]:
        src=data/name
        old=src.read_bytes()
        dest=data/(key+".output")
        dest.write_bytes(b"retained\n")
        prior=dest.stat()
        route=[plain] if not ids else [HERE/"FileRun.lean",*ids,"--"]
        result=subprocess.run([sdk/"lean","-DwarningAsError=true","--run",*route,*operation,"--output",dest,src],
                              cwd=data,env=runenv,text=True,capture_output=True)
        out=dest.read_bytes()
        assert not result.stdout and src.read_bytes()==old
        if candidate is None:
            assert result.returncode==1 and out==b"retained\n" and dest.stat().st_mtime_ns==prior.st_mtime_ns and dest.stat().st_mode==prior.st_mode,(key,result)
        else:
            expected=bytearray(old)
            expected[word:word+8]=candidate.to_bytes(8,"little")
            assert result.returncode==0 and not result.stderr and out==expected,(key,result.stderr)
        report[key]={"source":digest(src),"output":digest(dest),"status":result.returncode,"diagnostic":result.stderr.strip()}
    return report

def migration(sdk,work,stage):
    # Bind the literal comparator to the original action before asking Lean about it.
    flags=subprocess.check_output(
        ["git","-C",HERE,"show",PRIOR["REV"]+":lean/Patchelf/CLI/Flags.lean"],text=True)
    start=flags.index("  if !a.replacements.isEmpty then",flags.index("def flagRunActions "))
    end=flags.index('  if !(a.byteStrings "--add-needed")',start)
    leaf=stage/"FlagMigration.lean"
    shutil.copyfile(HERE/leaf.name,leaf)
    literal=leaf.read_text().split("FlagRun Unit := do\n",1)[1].split("theorem replacement",1)[0]
    assert literal==flags[start:end]
    runenv=env(sdk,work)
    runenv["LEAN_PATH"]=os.pathsep.join(map(str,[stage,work]))
    subprocess.run([sdk/"lean","-DwarningAsError=true","-o","FlagMigration.olean",leaf.name],
                   env=runenv,cwd=stage,check=True)
    subprocess.run([sdk/"leanchecker","FlagMigration"],env=runenv,cwd=stage,check=True)
    audit=subprocess.check_output([sdk/"lean","-DwarningAsError=true",HERE/"FileAudit.lean"],
                                  env=runenv,cwd=stage,text=True).strip()
    assert audit=="347 declarations",audit

def verify(sdk,work,stage,build=True,record=False):
    graph=bindings(sdk,work,build)
    seen=set()
    def visit(n):
        if n in seen:return
        seen.add(n)
        for k in graph[n]["imports"]:visit(k)
    visit("Patchelf.Main")
    assert seen==set(graph)
    result={"source":PRIOR["REV"],"cost":[len(seen),sum(graph[n]["lines"] for n in seen),sum(len(graph[n]["imports"]) for n in seen)],"cases":review(sdk,work,stage)}
    if record:
        (HERE/"bindings.json.gz").write_bytes(gzip.compress(json.dumps(graph,sort_keys=True,separators=(",",":")).encode(),mtime=0))
        (HERE/"result.json").write_text(json.dumps(result,indent=2)+"\n")
    else:
        assert graph==json.loads(gzip.decompress((HERE/"bindings.json.gz").read_bytes()))
        assert result==json.loads((HERE/"result.json").read_text())
    migration(sdk,work,stage)
    print(result["cost"])

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sdk",type=Path)
    parser.add_argument("--product",type=Path,help="authenticate and reuse a complete final flat product")
    args=parser.parse_args()
    with TemporaryDirectory(prefix="patchelf-enrolled-file-") as temp:
        stage=Path(temp)
        work=args.product.resolve() if args.product else stage/"product"
        if not args.product: sources(work)
        verify(args.sdk.resolve(),work,stage,build=not args.product)
