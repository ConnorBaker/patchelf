"""Recompile the projected-pool readers on the verified enclosing proof build."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
p=argparse.ArgumentParser(description=__doc__)
for key in ("parent","sdk","cli","objects","out"):
    p.add_argument("--"+key,type=Path,required=True)
a=p.parse_args()
here=Path(__file__).resolve().parent
rec=json.loads((here/"results.json").read_text())
out=a.out.resolve()
out.mkdir(exist_ok=False)
for f in a.parent.resolve().iterdir():
    (out/f.name).symlink_to(f)
env={"PATH":os.environ["PATH"],"HOME":os.environ["HOME"],"LEAN_PATH":os.pathsep.join(map(str,[out,a.cli.resolve()]))}
lean=[str((a.sdk/"lean").resolve()),"-j1","-DwarningAsError=true","-DmaxHeartbeats=200000"]
for n,info in rec["modules"].items():
    name=n+".lean"
    src=out/name
    src.unlink(missing_ok=True)
    shutil.copyfile(here/name if (here/name).exists() else a.parent/name,src)
    patch=here/(n+".patch")
    if patch.exists():
        subprocess.run(["patch","-s","-p0","-i",patch],cwd=out,check=True)
    if hashlib.sha256(src.read_bytes()).hexdigest()!=info["source"]:
        raise ValueError(n+" source mismatch")
    obj=out/(n+".olean")
    obj.unlink(missing_ok=True)
    subprocess.run(lean+["-o",obj,src],cwd=out,env=env,check=True)
fs=[a.objects.resolve()/(kind+"-"+client) for kind in ["same","shadow"] for client in ["object","provider"]]
result=subprocess.check_output(lean+["--run",here/"OneMain.lean",*fs],cwd=out,env=env,text=True)
(out/"run.txt").write_text(result)
if result.count("certified-one realized-spelling=true")!=4:
    raise ValueError(result)
print(result)
