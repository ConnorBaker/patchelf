"""Build the additional public and comparison leaves over an existing verified adaptive parent."""
from pathlib import Path
import argparse, hashlib, json, os, subprocess
parser = argparse.ArgumentParser(description=__doc__)
for arg in ["lake", "mathlib", "imports", "output"]:
    parser.add_argument("--"+arg, type=Path, required=True)
args=parser.parse_args()
pkg=Path(__file__).resolve().parent
out=args.output.resolve()
out.mkdir(parents=True,exist_ok=False)
env=dict(os.environ, LEAN_PATH=os.pathsep.join([str(out),str(args.imports.resolve())]))
pins=json.loads((pkg/"verification.json").read_text())
for directory,names in [
    ("sources",["AppendEager","PackagingAppend","PackagingAppendUseful","PackagingAppendMain"]),
    ("comparison",["TailAdmission","AppendDomain","ReflectAppend","TailPriority","SharedAdaptive"])]:
    for name in names:
        src=pkg/directory/(name+".lean")
        pin=(pins["new_leaves"] if directory=="sources" else pins["comparison_leaves"])[name]
        assert hashlib.sha256(src.read_bytes()).hexdigest()==pin["source_sha256"]
        subprocess.run([args.lake.resolve(),"env","lean","-DwarningAsError=true","-DmaxHeartbeats=200000",
                        "-R",src.parent,"-o",out/(name+".olean"),src],
                       check=True,env=env,cwd=args.mathlib.resolve())
