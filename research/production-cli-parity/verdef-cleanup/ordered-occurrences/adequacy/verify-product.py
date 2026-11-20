"""Rebuild the ordered reader, selection/dispatch equivalence, and current source-qualified cleanup."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

ap=argparse.ArgumentParser(description=__doc__)
for n in ("research","project","sdk","out"):
    ap.add_argument("--"+n,type=Path,required=True)
a=ap.parse_args()
record=a.research.resolve()/"research/production-cli-parity/verdef-cleanup"
pkg=record/"ordered-occurrences"
adequacy=pkg/"adequacy"
proj=a.project.resolve()
out=a.out.resolve()
out.mkdir(parents=True,exist_ok=False)
project_git=subprocess.check_output(["git","-C",proj,"rev-parse","HEAD"],text=True).strip()
product=proj/".lake/build/bin/patchelf"
sdk=a.sdk.resolve()
exe=sdk/"bin/lean"
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(proj/"Patchelf/Elf/VersionDefinitions.lean")==json.loads((pkg/"build.json").read_text())["product_new_source"]
proof=out/"proof"
proof.mkdir()
for f in [*record.glob("*.lean"),record/"sources.json",record/"replay.py"]:
    shutil.copyfile(f,proof/f.name)
for patch in (pkg/"proof.patch",adequacy/"current-caller.patch"):
    subprocess.run(["patch","--batch","--fuzz=0","-p1","-i",str(patch)],cwd=proof,check=True)
if "def viewTables " in (proj/"Patchelf/Elf/ClassView.lean").read_text():
    target=proof/"VerdefSelect.lean"
    src=target.read_text()
    for old,new in [("  unfold view\n","  unfold view viewTables\n"),("  unfold View.backing\n","  unfold View.backing View.backingWith\n")]:
        assert src.count(old)==1
        src=src.replace(old,new)
    target.write_text(src)
subprocess.run([sys.executable,adequacy/"refresh.py",proof],check=True)
subprocess.run([sys.executable,adequacy/"check.py",proj],check=True)
e=out/"equivalence";e.mkdir()
env={k:os.environ[k] for k in ("PATH","HOME")}
env["LEAN_PATH"]=os.pathsep.join(map(str,(e,proj/".lake/build/lib/lean",proj/".lake/packages/Cli/.lake/build/lib/lean")))
for n in ("Snapshot","Equivalence","Caller","Audit"):
    shutil.copyfile(adequacy/(n+".lean"),e/(n+".lean"))
    cmd=[exe,"-DwarningAsError=true","-DmaxHeartbeats=200000","-j1"]
    with (e/(n+".log")).open("w") as f:
        subprocess.run([*cmd,"-o",n+".olean",n+".lean"],cwd=e,env=env,check=True,stdout=f,stderr=subprocess.STDOUT)
checks=subprocess.run([sys.executable,proof/"replay.py","--lean",exe,"--project",proj,"--binary",product,"--result",out/"cleanup"],stdout=(out/"cleanup.log").open("w"),stderr=subprocess.STDOUT)
checks.check_returncode()
(out/"result.json").write_text(json.dumps({"product_commit":project_git,"binary_sha256":sha(product),"proof_manifest":sha(proof/"sources.json"),"cleanup":json.loads((out/"cleanup/result.json").read_text())},indent=2)+"\n")
