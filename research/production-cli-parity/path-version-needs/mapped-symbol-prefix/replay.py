"""Check both the historical and the actual selected module against one licensed SDK prefix."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

p = argparse.ArgumentParser(description=__doc__)
for n in ("repo","sdk","parents","work"):
    p.add_argument("--"+n,type=Path,required=True)
p.add_argument("--input",action="append",type=Path,default=[])
a = p.parse_args()
repo,sdk,base,work = [f.resolve() for f in (a.repo,a.sdk,a.parents,a.work)]
here = Path(__file__).resolve().parent
product = (here/"product.pin").read_text().strip()
old = "a0b6d2d367ca8e4fae849f6ce46bc2f4ee1622bf"
name = "Patchelf.Elf.PathSymbolNames"
needs = "Patchelf.Elf.PathVersionNeeds"
info = json.loads((here/"bindings.json").read_text())
inventory=json.load(gzip.open(here/"inventory.json.gz"))
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def module(n):
    return Path(*n.split("."))
def git(rev,n):
    return subprocess.check_output(["git","-C",repo,"show",rev+":lean/"+str(module(n).with_suffix(".lean"))])
def command(root,env,*args):
    subprocess.run([*args],cwd=root,env=env,check=True)
def compile(root,env,n):
    f = module(n)
    command(root,env,sdk/"bin/lean","-DwarningAsError=true","-o",f.with_suffix(".olean"),f.with_suffix(".lean"))
work.mkdir(parents=True,exist_ok=False)
live=work/"candidate"
live.mkdir()
# A split Lean module family is linked together. The actual selected module and
# its only dependent in the import consumer are recompiled at their canonical names.
for n,records in info["product"].items():
    for ext,expected in records.items():
        path=module(n).with_suffix(ext)
        if sha(base/path)!=expected:
            raise ValueError(f"unexpected parent {path}")
        if n not in (name,needs):
            (live/path).parent.mkdir(parents=True,exist_ok=True)
            (live/path).symlink_to(base/path)
for record in inventory["records"].values():
    for rel, digest in record["sdk"].items():
        if sha(sdk/rel)!=digest:
            raise ValueError(f"unexpected SDK facet {rel}")
original=work/"original.lean"
original.write_bytes(git(old,name))
selected=live/module(name).with_suffix(".lean")
selected.write_bytes(git(product,name))
(live/module(needs).with_suffix(".lean")).write_bytes(git(product,needs))
env=dict(os.environ,PATH=str(sdk/"bin")+":"+os.environ["PATH"],LEAN_PATH=str(work)+":"+str(base))
command(work,env,"python3",here/"emit.py",original,selected,work)
for n in ["Law","Full","Public","Cases","Bench","Origins"]:
    shutil.copyfile(here/(n+".lean"),work/(n+".lean"))
for n in ["Shared","Law","Full","Reader","Public"]:
    if sha(work/(n+".lean"))!=info["fresh"][n]["source"]:
        raise ValueError(n)
    compile(work,env,n)
    if sha(work/(n+".olean"))!=info["fresh"][n]["olean"]:
        raise ValueError(n)
command(work,env,sdk/"bin/leanchecker","Public")
command(work,env,sdk/"bin/lean","--run","Cases.lean")
command(work,env,"python3",here/"canonical.py",original,work,live)
shutil.copyfile(work/"Law.lean",live/"Law.lean")
env2=dict(env,LEAN_PATH=str(live)+":"+str(base))
for n in [name,needs,"Law","CanonicalRole","Canonical"]:
    compile(live,env2,n)
    record=info["canonical"][n]
    if sha(live/module(n).with_suffix(".lean"))!=record["source"] or sha(live/module(n).with_suffix(".olean"))!=record["olean"]:
        raise ValueError(n)
command(live,env2,sdk/"bin/leanchecker","Canonical")
for f in a.input:
    command(work,env,sdk/"bin/lean","--run","Origins.lean",f.resolve())
    command(work,env,sdk/"bin/lean","--run","Bench.lean","imports",f.resolve())
