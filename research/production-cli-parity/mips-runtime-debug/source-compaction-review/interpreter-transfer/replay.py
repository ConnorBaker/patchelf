"""Replay the exact MIPS research reverse dependencies without rebuilding production."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
if len(sys.argv) != 6:
    sys.exit("usage: replay.py NEW_DIR SDK OLD41E_PRODUCT_LEAN NEW463_PRODUCT_LEAN NEW463_BINARY")
out, sdk, old, new, binary = (Path(s).resolve() for s in sys.argv[1:])
def git(root):
    return subprocess.check_output(["git","-C",root,"rev-parse","HEAD"],text=True).strip()
assert git(old) == "41e772d7032ab17a9ea5848acd1f99a145dd55f7"
assert git(new) == "4632802d23449d8d78ab61face66d1e077da5ae4"
out.mkdir()
for d in ["src", "imports", "log"]:
    (out/d).mkdir()
for name in ["fresh.py", "binding.py", "Audit.lean"]:
    src = here.parent / name
    text = src.read_text()
    if name == "binding.py":
        assert text.count("68a28ee6:lean/") == 1
        text = text.replace("68a28ee6:lean/","4632802d:lean/")
    if name == "Audit.lean":
        assert text.count(',"Plan"') == 1
        text = text.replace(',"Plan"',"")
    ((out/"src" if name == "Audit.lean" else out)/name).write_text(text)
shutil.copy2(here.parent/"joined/selected.json",out/"selected.json")
manifest = here.parent.parent/"qualified-mapped-removal/joined-5df/manifest.json"
selected = json.loads(manifest.read_text())
dirs = sorted({(manifest.parent / f["path"]).parent for f in selected["sources"].values()})
subprocess.run([sys.executable,out/"binding.py",new,out/"product.json"],check=True)
subprocess.run([sys.executable,out/"fresh.py",new,sdk,binary,*dirs],check=True)
subprocess.run([sys.executable,here/"reverse.py",old,new,out,out/"reverse.json"],check=True)
env = dict(os.environ, PATH=str(sdk/"bin")+":"+os.environ["PATH"],
           LEAN_PATH=":".join(str(p) for p in [out/"imports",new/".lake/build/lib/lean",new/".lake/packages/Cli/.lake/build/lib/lean"]))
for name, cmd in [("audit",["lean","-j1","-DmaxHeartbeats=200000","-DwarningAsError=true","Audit.lean"]),
                  ("kernel",["leanchecker","-v","Join","Certify"])]:
    with (out/(name+".log")).open("w") as stream:
        subprocess.run(cmd,cwd=out/"src",env=env,stdout=stream,stderr=subprocess.STDOUT,check=True)
record=json.loads((here/"receipt.json").read_text())
assert json.loads((out/"reverse.json").read_text())==record["reverse"]
assert sorted((out/"audit.log").read_text().splitlines())==sorted(record["standardAxiomAudit"])
assert hashlib.sha256(binary.read_bytes()).hexdigest()==record["native"]
