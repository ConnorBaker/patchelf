"""Reproduce five linked object hashes with the explicit genuine normal input roster."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

packet = Path(__file__).resolve().parent
arg = argparse.ArgumentParser(description=__doc__)
arg.add_argument("repository",type=Path)
arg.add_argument("parent",type=Path,help="bound 42bf Main tier")
arg.add_argument("sdk",type=Path)
opts=arg.parse_args()
repo, donor, sdk=(p.resolve() for p in (opts.repository,opts.parent,opts.sdk))
spec="7810aa9f4fd1bd94f30036fc64b0b77c7a990e3a:research/production-cli-parity/provider-name-retention/provider-only/native-42bfde9a/bindings.json.gz"
n=json.loads(gzip.decompress(subprocess.check_output(["git","show",spec],cwd=repo)))
expect=json.loads(gzip.decompress((packet/"canonical-objects.json.gz").read_bytes()))
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
modules=["Patchelf.Elf."+s for s in ("LayoutEngine","GrowEOF","ProgramTablePlacement","Encoder","PoolGrowth")]
def path(prefix,module,suffix):
    return prefix/(module.replace(".","/")+suffix)
with tempfile.TemporaryDirectory(prefix="section-normal-objects-") as temp:
    for variant in ("parent","matched"):
        work=Path(temp)/variant
        def run(args):
            subprocess.run(args,cwd=work,env={**os.environ,"LEAN_PATH":str(work),"LEAN_NUM_THREADS":"2"},check=True)
        for dep in set().union(*(n["setups"][m]["imports"].keys() for m in modules))-set(modules):
            for suffix in (".olean",".olean.server",".olean.private",".ir"):
                src=path(donor,dep,suffix);dest=path(work,dep,suffix)
                dest.parent.mkdir(parents=True,exist_ok=True)
                dest.symlink_to(src.resolve())
        for m in modules:
            stem=m.replace(".","/");src=path(work,m,".lean");src.parent.mkdir(exist_ok=True,parents=True)
            shutil.copyfile(path(donor,m,".lean"),src)
            if variant=="matched" and m==modules[0]:
                run(["patch","-s","-p2","-i",str(packet/"product.patch")])
            r=expect[variant][m]; assert digest(src)==r["source"]
            imports={}
            for dep,artifacts in n["setups"][m]["imports"].items():
                paths=[path(work,dep,"."+file.split(".lake/build/lib/lean/")[-1].split(".",1)[1]) for file in artifacts]
                assert {p.name:digest(p) for p in paths}==r["imports"][dep]
                imports[dep]=[str(p) for p in paths]
            setup=path(work,m,".setup.json")
            setup.write_text(json.dumps(dict(name=m,package="patchelf",isModule=True,importArts=imports,dynlibs=[],plugins=[],options={})))
            c=path(work,m,".c");o=path(work,m,".c.o.export")
            run([sdk/"bin/lean","-s","131072","--setup="+str(setup),"-c",c,"-o",stem+".olean",stem+".lean"])
            run([sdk/"bin/leanc","-c","-o",o,c,"-O3","-DNDEBUG","-DLEAN_EXPORTING"])
            for suffix,k in ((".ir","ir"),(".olean","public"),(".c","c"),(".c.o.export","object")):
                assert digest(path(work,m,suffix))==r[k],(m,k)
            assert digest(o)==n["objects"][".lake/build/ir/"+stem+".c.o.export"]
            print(variant,m,digest(o))
