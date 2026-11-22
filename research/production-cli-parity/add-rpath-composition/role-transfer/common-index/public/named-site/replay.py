"""Rebuild the named-reader successor against the verified ordinary predecessor."""
from concurrent.futures import ThreadPoolExecutor
import argparse
import gzip
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
sys.dont_write_bytecode=True
import cases
spec=importlib.util.spec_from_file_location("public_add",HERE.parent/"replay.py")
base=importlib.util.module_from_spec(spec)
spec.loader.exec_module(base)

def run(repo,sdk,selected,upstream,warm,w):
    old=base.roster(HERE.parent/"bindings.json.gz")
    g={k:v for k,v in old["roster"].items() if k.startswith(("Cli.","Patchelf."))}
    assert len(g)==146
    lower=warm
    if not lower:
        first=w/"parent";first.mkdir()
        base.run(repo,sdk,None,selected,upstream,first);lower=first/"lean"
    assert base.records(lower,g,sdk)==g
    top=w/"successor";top.mkdir()
    lib=top/"lean";lib.mkdir()
    (top/"version").write_bytes(sp.check_output(["git","-C",repo,"show",base.PREFIX+":version"]))
    env=os.environ|{"PATH":str(sdk)+os.pathsep+os.environ["PATH"],"LEAN_PATH":str(lib),"PYTHONDONTWRITEBYTECODE":"1"}
    def execute(cmd,**kwargs):return sp.run(cmd,env=env,cwd=lib,check=True,**kwargs)
    changed=base.reverse(g)
    for n,v in g.items():
        stem=n.replace(".","/")
        for ext in [".lean",*list(v["facets"] if n not in changed else {})]:
            dst=lib/(stem+ext);dst.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(lower/(stem+ext),dst)
    sp.run(["git","apply","-p1","--unsafe-paths",HERE/"product.patch"],cwd=top,check=True)
    todo=changed.copy()
    def compile_(n):
        stem=n.replace(".","/");execute([sdk/"lean",*base.FLAGS,"-o",stem+".olean",stem+".lean"])
    with ThreadPoolExecutor(4) as runners:
        while todo:
            now=sorted(n for n in todo if not set(g[n]["direct"])&todo);assert now
            list(runners.map(compile_,now));todo.difference_update(now)
    for f in ["AddRoles","Migration","Inspect","Observed"]:
        shutil.copyfile((HERE if f=="Observed" else HERE.parent)/(f+".lean"),lib/(f+".lean"))
        compile_(f)
    view=base.roster(HERE/"bindings.json.gz")["roster"]
    assert base.records(lib,view,sdk)==view
    for n in ("AddRoles","Migration"):execute([sdk/"leanchecker","--fresh",n])
    # Authenticate the complete unchanged tail of the explicitly offered comparison.
    oldsource=(lower/"Patchelf/CLI/Flags.lean").read_text()
    start=oldsource.index("  let (ready,_) ← pathOrNeededBytes a opts src out",oldsource.index("def storedRoleAppend"))
    end=oldsource.index("  return ready",start)+len("  return ready")
    assert oldsource[start:end] in (HERE/"Offered.lean").read_text() and oldsource[start:end] in (lib/"Patchelf/CLI/Flags.lean").read_text()
    inputs=w/"inputs";inputs.mkdir()
    pre=base.commands.controls(inputs,sdk,lower,base.OLD/"Run.lean",selected,upstream)
    assert json.loads(json.dumps(pre))==base.roster(HERE.parent/"commands.json.gz")
    new=cases.once(sdk,lower,lib,selected,w/"named",inputs/"moved/third",inputs/"moved/withdrawn")
    assert json.loads(json.dumps(new))==base.roster(HERE/"commands.json.gz")
    print("PASS 146 modules including the full affected reverse; both fresh proofs; normal ADD on coincident, separate and shadowed scalar origins")

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for k in ("repo","sdk_bin","selected","upstream"):parser.add_argument(k,type=Path)
    parser.add_argument("--warm-b606",type=Path)
    a=parser.parse_args()
    with TemporaryDirectory(prefix="named-role-add-") as w:
        run(a.repo.resolve(),a.sdk_bin.resolve(),a.selected.resolve(),a.upstream.resolve(),
            a.warm_b606.resolve() if a.warm_b606 else None,Path(w))
