"""Recheck the source refinement using a built, pinned production checkout and Lean SDK."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
for name in ("production", "sdk", "out"):
    parser.add_argument("--" + name, type=Path, required=True)
parser.add_argument("--source", type=Path)
parser.add_argument("--operand", type=Path)
parser.add_argument("--expected", default="accept")
args = parser.parse_args()
here = Path(__file__).resolve().parent
prod = args.production.resolve()
sdk = args.sdk.resolve()
out = args.out.resolve()
out.mkdir()
def git(directory, *opts):
    return subprocess.check_output(["git", "-C", directory, *opts])
prod_id = git(prod, "rev-parse", "HEAD").decode().strip()
assert prod_id in {"e133987c39a2f373a86eb082dd47fa7f87285bd6","4632802d23449d8d78ab61face66d1e077da5ae4","9796eb3df7ea874e93b056363d0a923040bc7790","744d274af14e705741beb2afd36f7cc0ef3ad256"}
assert not git(prod, "status", "--porcelain", "--untracked-files=no")
research = Path(git(here, "rev-parse", "--show-toplevel").decode().strip())
def old(dest, path):
    (out / dest).write_bytes(git(research, "show", "HEAD:research/production-cli-parity/" + path))
old("NoteMemoryView.lean", "foreign-stored-needed/dormant-cache/NoteMemoryView.lean")
subprocess.run(["patch", "--batch", "NoteMemoryView.lean", str(here.parent / "NoteMemoryView.patch")], cwd=out, check=True)
old("ForeignOutput.lean", "runpath-runtime-refinement/shadow-provider/mapped-version-need/two-public/sources/ForeignOutput.lean")
for name in ("InterpUseful", "Qualify", "Rebind", "Publish", "Witness"):
    shutil.copy(here.parent / (name + ".lean"), out)
for name in ("InterpUseful","Qualify"):
    subprocess.run(["patch","--batch", name+".lean",str(here/(name+".patch"))],cwd=out,check=True)
for name in ("Placement","Necessary","CompactCase"):
    shutil.copy(here/(name+".lean"),out)
if prod_id.startswith("744d274a"):
    subprocess.run(["patch","--batch","Publish.lean",str(here/"744-Publish.patch")],cwd=out,check=True)
if prod_id.startswith(("9796eb3d","744d274a")):
    subprocess.run(["patch","--batch","Placement.lean",str(here/"979-Placement.patch")],cwd=out,check=True)
lake = prod / "lean/.lake"
env = dict(os.environ, PATH=str(sdk / "bin") + os.pathsep + os.environ["PATH"],
           LEAN_PATH=os.pathsep.join(map(str,(out,lake/"build/lib/lean",lake/"packages/Cli/.lake/build/lib/lean"))))
def run(argv):
    proc = subprocess.run(argv, cwd=out, env=env, capture_output=True, text=True)
    print(proc.stdout, end="", flush=True)
    if proc.returncode:
        raise RuntimeError(proc.stderr + proc.stdout)
    return proc.stdout.strip()
def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()
receipt = {"production": prod_id, "sdk":run(["lean","--version"]), "modules":{}}
for module in ("NoteMemoryView","ForeignOutput","InterpUseful","Qualify","Rebind","Publish","Witness","Placement","Necessary","CompactCase"):
    name=module+".lean"
    msg = run(["lean","-j1","-DwarningAsError=true","-DmaxHeartbeats=200000","-o",module+".olean",name])
    receipt["modules"][module]={"source":sha(out/name),"artifact":sha(out/(module+".olean")), "message":msg}
for name in ("Publish","Placement","Necessary"):
    run(["leanchecker",name])
if args.source or args.operand:
    assert args.source and args.operand
    receipt["witness"]=run(["lean","--run","Witness.lean",str(args.source.resolve()),str(args.operand.resolve()),args.expected])
(out/"result.json").write_text(json.dumps(receipt, indent=2)+"\n")
