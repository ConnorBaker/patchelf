"""Compile independently reachable modules of the pinned ordinary Main and enrolled Run on 4.36."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess as sp
from tempfile import TemporaryDirectory
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
ROOT = Path(sp.check_output(["git","-C",HERE,"rev-parse","--show-toplevel"],text=True).strip())
SOURCE = HERE.parents[2]/"source-schedule"
MODERN = "84a7026b31a71cea973572fb504b6e373c462d96"
PIN = "4ccd833ed8c5e49da2584706ae142dc0ceb9960d"


def git(pin, path):
    return sp.check_output(["git","-C",ROOT,"show",pin+":"+str(path)])


def build(w, sdk, cli, report):
    parent = next(p for p in HERE.parents if p.name == "bootstrap")
    table = json.loads(gzip.decompress(git(PIN,(parent/"bindings.json.gz").relative_to(ROOT))))
    assert table["source"].startswith("15113183")
    assert "b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a" in sp.check_output([sdk/"lean","--version"],text=True)
    src,lib = w/"src",w/"lib"
    src.mkdir(); lib.mkdir()
    env = os.environ | {"PATH":str(sdk)+os.pathsep+os.environ["PATH"], "LEAN_PATH":str(lib)}
    (w/"version").write_bytes(git(table["source"],"version"))
    deps = {}
    for n,row in table["modules"].items():
        rel = n.replace(".","/")+".lean"
        if n.startswith("Cli."):
            data = (sp.check_output(["git","-C",cli,"show",table["Cli"]+":"+rel]) if cli else
                    urlopen("https://raw.githubusercontent.com/leanprover/lean4-cli/"+table["Cli"]+"/"+rel).read())
        else: data = git(table["source"],"lean/"+rel)
        assert hashlib.sha256(data).hexdigest() == row["source"],n
        path=src/rel
        path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(data)
        deps[n]=set(row["direct"])
    assert len(deps)==148
    for name,path,pin,imports in [
        ("CoreInfix",HERE.parents[1]/"CoreInfix.lean",MODERN,[]),
        ("Preferred",HERE.parent/"Preferred.lean",MODERN,["CoreInfix"]),
        ("Schedule",SOURCE/"Schedule.lean",PIN,["Patchelf.Elf.MappedPathSet","Preferred"]),
        ("Apply",SOURCE/"Apply.lean",PIN,["Schedule","Patchelf.CLI.Flags"]),
        ("Run",SOURCE/"Run.lean",PIN,["Apply"])]:
        (src/(name+".lean")).write_bytes(git(pin,path.relative_to(ROOT)))
        deps[name]=set(imports)
    for pin,path in [(PIN,SOURCE/"flags.patch"),(MODERN,HERE.parent/"replacement.patch")]:
        sp.run(["patch","-s","-p1"],input=git(pin,path.relative_to(ROOT)),cwd=src,check=True)
    manifest={n:{"sha256":hashlib.sha256((src/(n.replace(".","/")+".lean")).read_bytes()).hexdigest(),
                 "lines":len((src/(n.replace(".","/")+".lean")).read_bytes().splitlines()),"direct":sorted(ds)}
              for n,ds in sorted(deps.items())}
    prior=json.loads(git(PIN,(SOURCE/"verified.json").relative_to(ROOT)))["build"]["recompiled"]
    for n in ("Patchelf.CLI.Flags","Patchelf.Main","Run"):
        assert manifest[n]["sha256"]==prior[n]["source"]
    def closure(n):
        seen=set(); todo=[n]
        while todo:
            k=todo.pop()
            if k not in seen:
                seen.add(k); todo.extend(deps[k])
        return [len(seen),sum(manifest[k]["lines"] for k in seen)]
    strict_fail,failed,compiled={},{},[]
    def attempt(n):
        rel=n.replace(".","/"); obj=lib/(rel+".olean"); obj.parent.mkdir(exist_ok=True,parents=True)
        def invoke(strict):
            return sp.run([sdk/"lean","-DwarningAsError="+str(strict).lower(),"-DmaxHeartbeats=200000",
                "-o",obj,rel+".lean"],cwd=src,env=env,text=True,stdout=sp.PIPE,stderr=sp.STDOUT)
        run=invoke(True)
        if run.returncode:
            strict_fail[n]=run.stdout
            run=invoke(False)
        if run.returncode:
            failed[n]=run.stdout
        else: compiled.append(n)
    todo=set(deps)
    with ThreadPoolExecutor(max_workers=3) as pool:
        while ready:=sorted(n for n in todo if deps[n].issubset(compiled)):
            list(pool.map(attempt,ready))
            todo.difference_update(ready)
    result={"sources":manifest,"sourceCosts":{n:closure(n) for n in ("Patchelf.Main","Run")},"inputModules":len(deps),"sourcePhysical":sum(len(x.read_bytes().splitlines()) for x in src.rglob("*.lean")),
        "compiled":sorted(compiled),"strictFailures":dict(sorted(strict_fail.items())),
        "hardFailures":dict(sorted(failed.items())),"blocked":sorted(todo),
        "roots":{n:n in compiled for n in ["Patchelf.Main","Run"]},
        "facetBytes":sum(p.stat().st_size for p in lib.rglob("*") if p.is_file())}
    report.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
    print("compiled",len(compiled),"failed",sorted(failed),"blocked",len(todo),"roots",result["roots"],flush=True)
    if all(result["roots"].values()):
        raise RuntimeError("Run compiled; exercise whole SET before concluding")


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("sdk",type=Path);ap.add_argument("report",type=Path);ap.add_argument("--cli",type=Path)
    a=ap.parse_args()
    with TemporaryDirectory(prefix="modern-ordinary-") as d:
        build(Path(d),a.sdk.resolve(),a.cli,a.report.resolve())
