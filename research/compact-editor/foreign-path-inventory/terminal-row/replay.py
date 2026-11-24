"""Check the original terminal-row law on the released editor and run independent packages."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
BASE = "ce4c81d585439b8e5a2bf801e96b0d447bc9a84c"
BAT = "4af7237d146261353907b06a01b6f3fc06cfa067"
INPUTS = "d78afef7f822cff70f40b480e688541dc6dec940"

def read(repo,rev,name):
    return subprocess.check_output(["git","show",rev+":"+name],cwd=repo)

def materialize(work):
    wire=read(REPO,INPUTS,"research/compact-editor/field-codec/OriginalFlagWire.lean").decode()
    wire=wire.split("/-- The source flags")[0]+"end Editor.Dynamic\n"
    (work/"Wire.lean").write_text(wire.replace("if_pos","ite_eq_left").replace("if_neg","ite_eq_right"))
    shutil.copyfile(HERE/"Terminal.lean",work/"Terminal.lean")

def run(work,args):
    assert "version 4.36.0-rc2" in subprocess.check_output(["lean","--version"],text=True)
    lib = args.library
    if lib is None:
        with tempfile.TemporaryFile() as archive:
            subprocess.run(["git","archive",BASE,"editor"],cwd=REPO,stdout=archive,check=True)
            archive.seek(0)
            subprocess.run(["tar","-x"],cwd=work,stdin=archive,check=True)
        subprocess.run(["lake","build","Editor.DynamicPrefixProof"],cwd=work/"editor",check=True)
        lib = work/"editor/.lake/build/lib/lean"
    for name,digest in json.loads((HERE/"bindings.json").read_text()).items():
        m = "Editor/"+name+".olean"; contents=(lib/m).read_bytes()
        assert hashlib.sha256(contents).hexdigest()==digest, m
        (work/m).parent.mkdir(exist_ok=True)
        (work/m).write_bytes(contents)
    tool="Batteries/Tactic/OpenPrivate"
    (work/tool).parent.mkdir(parents=True)
    (work/(tool+".lean")).write_bytes(read(args.batteries,BAT,tool+".lean"))
    materialize(work)
    env=dict(os.environ,LEAN_PATH=str(work))
    for m in [tool,"Wire","Terminal"]:
        subprocess.run(["lean","-DwarningAsError=true","-DmaxHeartbeats=200000","-o",m+".olean",m+".lean"],cwd=work,env=env,check=True)
    (work/"Audit.lean").write_text("import Terminal\n#print axioms TerminalRow.insert\n#print axioms TerminalRow.atStop\n")
    subprocess.run(["lean","-o","Audit.olean","Audit.lean"],cwd=work,env=env,check=True)
    if args.kernel: subprocess.run(["leanchecker","--fresh","Audit"],cwd=work,env=env,check=True)
    if args.cases:
        from packages import comparisons, native_case
        if args.native:
            assert hashlib.sha256(args.native.read_bytes()).hexdigest()=="515566010fb0ac5786266efc54fe4fd5b84c9c3a5402e2988ce2c187204450ff"
        comparisons(work,env)
        native_case(work,env,args.native and args.native.resolve())

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--library",type=Path,help="reuse matching cut-aware proof library")
    p.add_argument("--batteries",type=Path,default=Path.home()/"Packages/mathlib4/.lake/packages/batteries")
    p.add_argument("--native",type=Path,help="also test the pinned comparison executable")
    p.add_argument("--kernel",action="store_true")
    p.add_argument("--cases",action="store_true")
    with tempfile.TemporaryDirectory(prefix="terminal-row-check-") as path: run(Path(path),p.parse_args())
