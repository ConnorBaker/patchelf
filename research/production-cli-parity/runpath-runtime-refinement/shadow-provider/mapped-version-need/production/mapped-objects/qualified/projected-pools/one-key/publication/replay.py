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
parser.add_argument("--two-key-fixtures", type=Path, help="also rebuild the joined two-key command and check its six original source qualifiers")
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
(out/"Patchelf").mkdir()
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
modules = dict(graph["orderedResearch"])
if a.two_key_fixtures is not None:
    if pin != "f233c0b6b995fbfb63b0361d1814db236a038550":
        parser.error("the two-key rebind uses the joined f233c0b6 source")
    for name, pair in json.loads((here/"two-key-modules.json").read_text()).items():
        if name in modules and modules[name][0] != pair[0]:
            raise ValueError("inconsistent shared research source: "+name)
        modules[name] = pair
for name,(h,_) in modules.items():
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

if a.two_key_fixtures is not None:
    baseline = json.loads((here.parents[2]/"results.json").read_text())
    inputs = [a.two_key_fixtures.resolve()/name for name in sorted(baseline["swapNative"])]
    for f in inputs:
        if digest(f) != baseline["swapNative"][f.name]["original"]:
            raise ValueError("unexpected two-key source: "+f.name)
    driver = out/"CheckSwaps.lean"
    driver.write_text("import SwapCase\n#eval inspectSwap "+json.dumps(list(map(str,inputs)))+"\n")
    result = subprocess.check_output(lean+[driver],cwd=out,env=env,text=True)
    if sorted(line.split("/")[-1] for line in result.splitlines()) != sorted(baseline["swapCertificates"]):
        raise ValueError(result)
    sdk_env = dict(env,PATH=str(a.sdk.resolve())+os.pathsep+env["PATH"])
    for module in ("WritePublic136","PublicObjects"):
        subprocess.run([a.sdk.resolve()/"leanchecker",module],cwd=out,env=sdk_env,check=True)
    print(result)
