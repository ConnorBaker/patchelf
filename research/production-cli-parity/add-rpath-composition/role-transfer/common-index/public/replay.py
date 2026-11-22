"""Reconstruct the two modified source files and the exact affected VM closure."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
import commands

HERE = Path(__file__).resolve().parent
OLD = HERE.parents[2] / "checked-set-retry"
PRODUCT = "b606a959db75f4c44739d6dd11e731a17c3d1bbc"
PREFIX = "f64a5ad6781a5122084a318633b1fcadc381ebc5"
sha = commands.sha
FLAGS = ["-DwarningAsError=true", "-DmaxHeartbeats=200000"]
EXTS = (".ir", ".olean", ".olean.private", ".olean.server")

def roster(path):
    return json.load(gzip.open(path))

def reverse(graph):
    changed = {"Patchelf.CLI.Flags", "Patchelf.Elf.MappedPathSet"}
    while more := {m for m,v in graph.items() if set(v["direct"]) & changed} - changed:
        changed.update(more)
    return changed

def records(base, names, sdk):
    env = os.environ | {"PATH":str(sdk)+os.pathsep+os.environ["PATH"],"LEAN_PATH":str(base)}
    def record(m):
        stem = m.replace(".","/")
        src = base/(stem+".lean")
        content=src.read_bytes()
        deps=sp.check_output([sdk/"lean","--deps",stem+".lean"],cwd=base,env=env,text=True).splitlines()
        direct = sorted({str(Path(d).relative_to(base))[:-6].replace("/",".") for d in deps if Path(d).is_relative_to(base)})
        return m, {"source":sha(content),"physical":len(content.splitlines()),
                   "nonblank":sum(bool(x.strip()) for x in content.splitlines()),"direct":direct,
                   "facets":{ext:sha((base/(stem+ext)).read_bytes()) for ext in EXTS if (base/(stem+ext)).exists()}}
    with ThreadPoolExecutor(4) as workers:
        return dict(workers.map(record, names))

def run(repo, sdk, warm, selected, upstream, work):
    graph = roster(OLD/"bindings.json.gz")["roster"]
    final = roster(HERE/"bindings.json.gz")
    changed = reverse(graph)
    assert sorted(changed)==final["rebuilt"] and len(changed)==18
    base = work/"lean";base.mkdir()
    env = os.environ | {"PATH":str(sdk)+os.pathsep+os.environ["PATH"],"LEAN_PATH":str(base),"PYTHONDONTWRITEBYTECODE":"1"}
    def git(path): return sp.check_output(["git","-C",repo,"show",PREFIX+":"+path])
    def execute(args, **kwargs): return sp.run(args,cwd=base,env=env,check=True,**kwargs)
    (work/"version").write_bytes(git("version"))
    vendor=repo/"research/production-cli-parity/foreign-official-mips-pages/same-spelling-mode/normal-public/vendor"
    for m,v in graph.items():
        stem=m.replace(".","/"); src=base/(stem+".lean")
        src.parent.mkdir(parents=True,exist_ok=True)
        data=git("lean/"+stem+".lean") if m.startswith("Patchelf.") else gzip.decompress((vendor/(m+".lean.gz")).read_bytes())
        assert sha(data)==v["source"],m
        src.write_bytes(data)
        if warm:
            for ext,h in v["facets"].items():
                f=warm/(stem+ext)
                assert sha(f.read_bytes())==h,(m,ext)
                if m not in changed:
                    shutil.copyfile(f,base/(stem+ext))
    def copied(source, begin, end):
        text=source.read_text();return text[text.index(begin):text.index(end,text.index(begin))].strip()
    migration=(HERE/"Migration.lean").read_text()
    for begin,end,renamed in [("def stored (","end Patchelf","priorStored"),("def acceptElected (","def checkElected","priorAccept"),("def addPathSet? (","def flagFile","addPathSet?")]:
        src=base/("Patchelf/CLI/Flags.lean" if "addPath" in begin else "Patchelf/Elf/MappedPathSet.lean")
        assert copied(src,begin,end).replace(begin,"def "+renamed+" (",1) in migration
    sp.run(["git","apply","-p1","--unsafe-paths",HERE/"product.patch"],cwd=work,check=True)
    for name in ("AddRoles","Migration","Inspect"):
        shutil.copyfile(HERE/(name+".lean"),base/(name+".lean"))
    todo=set(changed if warm else graph)
    def compile_(m):
        f=m.replace(".","/")
        execute([sdk/"lean",*FLAGS,"-o",f+".olean",f+".lean"])
    with ThreadPoolExecutor(4) as workers:
        while todo:
            ready=sorted(m for m in todo if not set(graph[m]["direct"])&todo)
            assert ready
            list(workers.map(compile_,ready));todo.difference_update(ready)
    for m in ("AddRoles","Migration","Inspect"):compile_(m)
    actual=records(base,final["roster"],sdk)
    assert actual==final["roster"],[(m,actual[m],v) for m,v in final["roster"].items() if v!=actual[m]][:1]
    for m in ("AddRoles","Migration"): execute([sdk/"leanchecker","--fresh",m])
    execute([sdk/"lean","-c",work/"args.c","Patchelf/CLI/FlagArgs.lean"])
    boxed=re.search(r'(?ms)^LEAN_EXPORT lean_object\* l_Patchelf_CLI_readArgumentFile___boxed\([^;]*?\) \{.*?^\}\n\}',(work/"args.c").read_text())
    assert boxed
    wrapper=work/"wrapper.c";wrapper.write_bytes(git("lean/ffi/posix.c")+b"\n"+boxed[0].encode()+b"\n")
    bridge=work/"args.so";execute(["cc","-shared","-fPIC","-I"+str(sdk.parent/"include"),wrapper,"-o",bridge])
    assert sha(selected.read_bytes())==commands.common.base.EDITORS["selected"]
    assert sha(upstream.read_bytes())==commands.common.base.EDITORS["upstream"]
    previous=execute([sys.executable,"-B",OLD/"cases.py",repo,work/"previous",sdk/"lean",OLD/"Run.lean",selected,upstream,bridge],capture_output=True)
    assert json.loads(previous.stdout)==roster(OLD/"cases.json.gz")
    execute([sdk/"lean","--run",OLD/"IOProbe.lean",work/"previous/control",work/"stream-sentinel"])
    outputs=commands.controls(work,sdk,base,OLD/"Run.lean",selected,upstream)
    assert json.loads(json.dumps(outputs))==roster(HERE/"commands.json.gz")
    print("PASS actual 18-module reverse, two fresh kernels, prior public/effect matrix and four independent-pool applications")

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for k in ("repo","sdk_bin","selected","upstream"):parser.add_argument(k,type=Path)
    parser.add_argument("--warm-f64a",type=Path)
    a=parser.parse_args()
    with TemporaryDirectory(prefix="public-role-add-") as tmp:
        run(a.repo.resolve(),a.sdk_bin.resolve(),a.warm_f64a.resolve() if a.warm_f64a else None,
            a.selected.resolve(),a.upstream.resolve(),Path(tmp))
