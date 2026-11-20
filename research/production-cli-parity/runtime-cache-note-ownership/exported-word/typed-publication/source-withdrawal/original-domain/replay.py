"""Reconstruct all research modules against the frozen production artifact cone."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import shutil

args=argparse.ArgumentParser()
for name in ("sdk","repo","product-lib","cli","work"):
    args.add_argument("--"+name,type=Path,required=True)
args.add_argument("--prior-manifest",type=Path)
args.add_argument("--prior-lib",type=Path)
cfg=args.parse_args()
assert bool(cfg.prior_manifest)==bool(cfg.prior_lib)
prior=json.load(gzip.open(cfg.prior_manifest))["modules"] if cfg.prior_manifest else {}
reused=set()

root=Path(__file__).resolve().parent
sdk,repo,product,cli,work=(x.resolve() for x in (cfg.sdk,cfg.repo,cfg.product_lib,cfg.cli,cfg.work))
work.mkdir(parents=True,exist_ok=False)
src,lib=work/"source",work/"lib"
src.mkdir(); lib.mkdir()
book=json.load(gzip.open(root/"bindings.json.gz"))
modules=book["modules"]
def hash_bytes(data):
    return hashlib.sha256(data).hexdigest()
def checked(path,expected):
    assert hash_bytes(path.read_bytes())==expected,(path,expected)
def read_git(tree,row):
    return subprocess.check_output(["git","-C",tree,"show",row["commit"]+":"+row["path"]])
for tool,digest in book["sdk"].items():
    checked(sdk/"bin"/tool,digest)
archive=tarfile.open(root/"research.tar.gz","r:gz")
for name,row in modules.items():
    rel=Path(*name.split("."))
    kind=row["kind"]
    if kind=="research":
        source=archive.extractfile(str(rel.with_suffix(".lean"))).read()
        if "commit" not in row: assert source==(root/row["path"]).read_bytes()
    else: source=read_git(cli if kind=="Cli" else repo,row)
    assert hash_bytes(source)==row["sourceSha"],name
    f=src/rel.with_suffix(".lean")
    f.parent.mkdir(parents=True,exist_ok=True)
    f.write_bytes(source)
    if kind=="research": continue
    for ext,digest in row["facets"].items():
        sub=rel.with_suffix(ext)
        inputs=[product/sub,cli/".lake/build/lib/lean"/sub]
        p=next(i for i in inputs if i.is_file())
        checked(p,digest)
        dst=lib/sub
        dst.parent.mkdir(parents=True,exist_ok=True)
        dst.symlink_to(p)
env={**os.environ,"LEAN_PATH":str(lib),"PATH":str(sdk/"bin")+os.pathsep+os.environ["PATH"]}
done=set()
def build(name):
    if name in done:return
    row=modules[name]
    for dep in row["direct"]:build(dep)
    rel=Path(*name.split("."))
    f=src/rel.with_suffix(".lean")
    lines=subprocess.check_output([sdk/"bin/lean","--deps",f],env=env,text=True).splitlines()
    roots,standard={},{}
    for line in lines:
        p=Path(line)
        if p.is_relative_to(sdk): standard[str(p.relative_to(sdk))]=hash_bytes(p.read_bytes())
        else: roots[".".join(p.relative_to(lib).with_suffix("").parts)]=hash_bytes(p.read_bytes())
    assert standard==row["sdk"] and roots==row["direct"],name
    traces=("sourceSha","objectSha","direct","sdk","facets")
    compatible=(name in prior and all(row.get(k)==prior[name].get(k) for k in traces)
                and all(dep in reused for dep in row["direct"]))
    if compatible: reused.add(name)
    if compatible and row["kind"]=="research":
        for ext,digest in row["facets"].items():
            old=cfg.prior_lib.resolve()/rel.with_suffix(ext)
            checked(old,digest)
            target=lib/rel.with_suffix(ext)
            target.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(old,target)
    elif row["kind"]=="research":
        o=lib/rel.with_suffix(".olean");o.parent.mkdir(parents=True,exist_ok=True)
        subprocess.run([sdk/"bin/lean","-DwarningAsError=true","--root="+str(src),"-o",o,f],cwd=src,env=env,check=True)
        for ext,digest in row["facets"].items():checked(lib/rel.with_suffix(ext),digest)
    done.add(name)
roots=json.loads((root/"costs.json").read_text())
for name in roots:build(name)
assert len(done)==len(modules)
for name in roots:
    subprocess.run([sdk/"bin/leanchecker",name],cwd=lib,env=env,check=True)
original=work/"original.so"
original.write_bytes(gzip.decompress((root/"original.so.gz").read_bytes()))
subprocess.run([sys.executable,root/"controls.py","--sdk",sdk,"--src",src,"--lib",lib,"--elf",original,"--out",work/"cases"],check=True)
subprocess.run([sys.executable,root/"resource_cases.py","--sdk",sdk,"--src",src,"--lib",lib,"--elf",original,"--out",work/"resources"],check=True)
print(f"{len(done)} modules, {sum(r['kind']=='research' and n not in reused for n,r in modules.items())} newly compiled; matched all controls.")
