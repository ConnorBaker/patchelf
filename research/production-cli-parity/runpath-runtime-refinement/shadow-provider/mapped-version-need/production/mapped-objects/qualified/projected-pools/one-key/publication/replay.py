"""Fresh-rebuild the literal --replace-needed proof on either pinned product."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
for key in ["product","research","sdk","objects","out"]:
    parser.add_argument("--"+key,type=Path,required=True)
a = parser.parse_args()
here = Path(__file__).resolve().parent
record = json.loads(gzip.decompress((here/"receipts.json.gz").read_bytes()))
product = a.product.resolve()
pin = subprocess.check_output(["git","-C",product,"rev-parse","HEAD"],text=True).strip()
graph = record["graphs"][pin]
source = product/"lean"
build = source/".lake/build/lib/lean"
out = a.out.resolve()
out.mkdir(exist_ok=False)
for f in (build/"Patchelf").rglob("*"):
    dest = out/f.relative_to(build)
    if f.is_dir():
        dest.mkdir(parents=True,exist_ok=True)
    elif f.is_file():
        dest.symlink_to(f)
def digest(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()
env = {"PATH":os.environ["PATH"],"HOME":os.environ["HOME"],"LEAN_PATH":os.pathsep.join(map(str,[out,source/".lake/packages/Cli/.lake/build/lib/lean"]))}
lean = [a.sdk.resolve()/"lean","-j1","-DwarningAsError=true","-DmaxHeartbeats=200000"]
for n,h in graph["projectSources"].items():
    f=Path(*n.split(".")).with_suffix(".lean")
    if digest(source/f)!=h:
        raise ValueError("product source differs: "+n)
for name,(h,_) in graph["orderedResearch"].items():
    f=Path(*name.split(".")).with_suffix(".lean")
    src=out/f
    src.unlink(missing_ok=True)
    src.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(here/f if (here/f).is_file() else a.research.resolve()/f,src)
    for path in ([here,here/"f233"] if pin.startswith("f233") else [here]):
        patch=path/(name+".patch")
        if patch.is_file():
            subprocess.run(["patch","-s","-p0","-i",patch],cwd=out,check=True)
    if digest(src)!=h:
        raise ValueError("research source differs: "+name)
    obj=src.with_suffix(".olean")
    obj.unlink(missing_ok=True)
    subprocess.run(lean+["-o",obj,src],cwd=out,env=env,check=True)
sources=[a.objects.resolve()/(k+"-"+b) for k in ["same","shadow"] for b in ["object","provider"]]
# Reuse the preceding kernel qualifier for the four immutable fixtures.
result=subprocess.check_output(lean+["--run",here.parent/"OneMain.lean",*sources],cwd=out,env=env,text=True)
if result.count("certified-one realized-spelling=true")!=4:
    raise ValueError(result)
print(result)
