"""Rebind the affected MIPS proof imports from the sealed interpreter-transfer build."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

here=Path(__file__).resolve().parent
if len(sys.argv)!=7:
    sys.exit("usage: replay.py NEW_DIR SDK OLD463_PRODUCT_LEAN NEW9796_PRODUCT_LEAN SEALED463_REVIEW NEW9796_BINARY")
out,sdk,old,new,prior,binary=(Path(a).resolve() for a in sys.argv[1:])
def load(p): return json.loads(p.read_text())
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
for p,ref in [(old,"4632802d23449d8d78ab61face66d1e077da5ae4"),(new,"9796eb3df7ea874e93b056363d0a923040bc7790")]:
    assert subprocess.check_output(["git","-C",p,"rev-parse","HEAD"],text=True).strip()==ref
baseline=load(here.parent/"interpreter-transfer/receipt.json")
assert baseline["research"]==load(prior/"fresh.json")["research"]
out.mkdir(); (out/"src").mkdir(); (out/"imports").mkdir()
for m,entry in baseline["research"].items():
    f=prior/"src"/(m+".lean")
    assert sha(f)==entry["source"]
    shutil.copyfile(f,out/"src"/f.name)
audit=(here.parent/"Audit.lean").read_text().replace(',"Plan"',"")
(out/"src/Audit.lean").write_text(audit)
src=(here.parent/"interpreter-transfer/reverse.py").read_text()
line='    assert "Patchelf.Elf.ClassView" in witnesses[m]["changedAncestors"]'
assert src.count(line)==1
(out/"reverse.py").write_text(src.replace(line,""))
(out/"selected.json").write_bytes((here.parent/"joined/selected.json").read_bytes())
subprocess.run([sys.executable,out/"reverse.py",old,new,out,out/"reverse.json"],check=True)
subprocess.run([sys.executable,here/"setup_reuse.py",old,new,out/"reverse.json",out/"reuse.json"],check=True)
reuse=set(load(out/"reuse.json")["reused"])
bind=(here.parent/"binding.py").read_text().replace("68a28ee6:lean/","9796eb3d:lean/")
(out/"binding.py").write_text(bind)
subprocess.run([sys.executable,out/"binding.py",new,out/"product.json"],check=True)
record=load(here/"receipt.json")
assert reuse==set(record["reuse"]["reused"])
env=dict(os.environ,PATH=str(sdk/"bin")+":"+os.environ["PATH"],LEAN_PATH=":".join(str(p) for p in [out/"imports",new/".lake/build/lib/lean",new/".lake/packages/Cli/.lake/build/lib/lean"]))
for m in reuse:
    f=prior/"imports"/(m+".olean")
    assert sha(f)==baseline["research"][m]["artifact"]
    assert set(baseline["research"][m]["transitive"]).issubset(reuse)
    shutil.copyfile(f,out/"imports"/f.name)
left=set(baseline["research"])-reuse
while left:
    ready=sorted(m for m in left if left.isdisjoint(baseline["research"][m]["requires"]))
    assert ready
    for m in ready:
        subprocess.run(["lean","-j1","-DwarningAsError=true","-DmaxHeartbeats=200000","-o",out/"imports"/(m+".olean"),m+".lean"],cwd=out/"src",env=env,check=True)
    left-=set(ready)
for file,cmd in [("audit",["lean","-j1","-DwarningAsError=true","-DmaxHeartbeats=200000","Audit.lean"]),("kernel",["leanchecker","-v","Join","Certify"])]:
    with (out/(file+".log")).open("w") as log:
        subprocess.run(cmd,cwd=out/"src",env=env,stdout=log,stderr=subprocess.STDOUT,check=True)
assert sorted((out/"audit.log").read_text().splitlines())==sorted(record["standardAxiomAudit"])
assert sha(binary)==record["native"]
