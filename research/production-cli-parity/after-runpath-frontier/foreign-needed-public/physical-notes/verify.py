"""Compile the reached foreign flag command from pinned publication facts and the actual production library."""
from pathlib import Path
import argparse
import hashlib
import os
import subprocess

p = argparse.ArgumentParser(description=__doc__)
for param in ("repo","product","lean","work"):
    p.add_argument("--"+param,type=Path,required=True)
p.add_argument("--revision",default="94d144362dd163668e358f4791457dc56f87eb81")
args = p.parse_args()
repo,prod,lean,work = (getattr(args,key).resolve() for key in ("repo","product","lean","work"))
this = Path(__file__).resolve().parent
base = "2394406b67bda2553ca4ba28c6ac8e6e78e08282"
commit = args.revision
assert commit in {"94d144362dd163668e358f4791457dc56f87eb81","62f0da282372962b18095adc438382505736a81f","edf21a184ed8a642fd61429deb932266e04d1b83","74ceefd79c8c81e2f95967e37b4f64eca188db3d"}
old = "research/production-cli-parity/after-runpath-frontier/production-needed-public/"
def git(path,*args):
    return subprocess.check_output(["git","-C",path,*args])
assert not git(prod,"diff",commit,"--","lean")
work.mkdir(parents=True,exist_ok=False)
src,lib = work/"src",work/"olean"
src.mkdir(); lib.mkdir()
env = {k:v for k,v in os.environ.items() if k in ("PATH","HOME","LANG","LC_ALL","TMPDIR")}
env["LEAN_PATH"] = os.pathsep.join(map(str,[lib,prod/"lean/.lake/build/lib/lean",prod/"lean/.lake/packages/Cli/.lake/build/lib/lean"]))
for name,origin,stop in [("Output","Output",None),("NeededDash","NeededDash",None),
                         ("ForeignArgs","NeededPublic","def sourceState"),
                         ("ForeignIngress","NeededIngress","theorem main_at"),
                         ("ForeignCommand",None,None),("ForeignWitness",None,None)]:
    content = git(repo,"show",base+":"+old+origin+".lean").decode() if origin else (this/(name+".lean")).read_text()
    if stop:
        content = content.split("\n"+stop,1)[0]+"\nend Patchelf.Research.NeededPublic\n"
        content = content.replace("import NeededPublic\n","import ForeignArgs\n")
    path=src/(name+".lean"); path.write_text(content)
    subprocess.run([lean,"-DwarningAsError=true","-DmaxHeartbeats=200000","-o",lib/(name+".olean"),path.name],cwd=src,env=env,check=True)
    print(name,hashlib.sha256(path.read_bytes()).hexdigest(),flush=True)
subprocess.run([lean,"-DwarningAsError=true",this/"Audit.lean"],cwd=this,env=env,check=True)
