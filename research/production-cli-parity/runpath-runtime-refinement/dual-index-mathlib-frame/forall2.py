"""Compile both actual stored-assignment proofs on the Mathlib-compatible SDK."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

parser=argparse.ArgumentParser(description=__doc__)
for key in ("repo","mathlib","lake","out"):
    parser.add_argument(key,type=Path)
a=parser.parse_args()
work=a.out.resolve()
work.mkdir()
packet=Path(__file__).resolve().parent
repo=a.repo.resolve()
mathlib=a.mathlib.resolve()
pin="b83eba6c34bd07b96e8bd7dd5ad01e1e61e6dbd0"
mods=["Layout","Basic","ClassView","ClassPages","PathBytes","ClassPlacement","ClassCacheNotes","StoredNeeded","PathIndexAssignments"]
src=work/"src"
srcdir=src/"Patchelf/Elf"
srcdir.mkdir(parents=True)
def source(mod):
    path="lean/Patchelf/Elf/"+mod+".lean"
    return subprocess.check_output(["git","-C",repo,"show",pin+":"+path]).decode()
for mod in mods:
    code=source(mod)
    if mod=="StoredNeeded":
        # Both branches need this same proof repair when moving from 4.29 to 4.36.
        needle="inside,Option.some.injEq] using same.symm"
        assert code.count(needle)==1
        code=code.replace(needle,"inside,Option.some.injEq,Option.getD_some] using same.symm")
    (srcdir/(mod+".lean")).write_text(code)
def run(out,label,args):
    env={k:os.environ[k] for k in ("HOME","PATH","LANG","LC_ALL","TMPDIR") if k in os.environ}
    env["LEAN_PATH"]=str(out)
    with (work/(label+".log")).open("w") as log:
        subprocess.run([a.lake.resolve(),"env","lean",*args],cwd=mathlib,env=env,stdout=log,stderr=subprocess.STDOUT,check=True)
def build(out,mod,label):
    run(out,label,["-DmaxHeartbeats=200000","-R",str(src),"-o",str(out/"Patchelf/Elf"/(mod+".olean")),str(srcdir/(mod+".lean"))])
base=work/"base"
(base/"Patchelf/Elf").mkdir(parents=True)
for mod in mods[:-2]:
    build(base,mod,mod)
counts={}
for variant in ("local","batteries"):
    out=work/variant
    shutil.copytree(base,out)
    helper=srcdir/"StoredNeeded.lean"
    if variant=="batteries":
        code=helper.read_text()
        left=code.index("inductive Aligned (");right=code.index("\ndef writes",left)
        code=code[:left]+"abbrev Aligned := @List.Forall₂\n"+code[right:]
        helper.write_text(code.replace("public import Std.Data.ByteSlice","public import Batteries.Data.List.Basic\npublic import Std.Data.ByteSlice"))
    counts[variant]=len(helper.read_text().splitlines())
    for mod in mods[-2:]:
        build(out,mod,variant+"-"+mod)
    run(out,variant+"-caller",["-DwarningAsError=true",str(packet/"ActualCaller.lean")])
    run(out,variant+"-controls",["--run",str(packet/"Controls32.lean")])
run(work/"batteries","relation",["-DwarningAsError=true",str(packet/"AssignmentRelation.lean")])
for trial in ("caller","controls"):
    assert (work/("local-"+trial+".log")).read_bytes()==(work/("batteries-"+trial+".log")).read_bytes()
print(json.dumps(dict(source=pin,mathlib=subprocess.check_output(["git","-C",mathlib,"rev-parse","HEAD"],text=True).strip(),
                      batteries=subprocess.check_output(["git","-C",mathlib/".lake/packages/batteries","rev-parse","HEAD"],text=True).strip(),
                      physical=counts,controls_sha256=hashlib.sha256((work/"local-controls.log").read_bytes()).hexdigest()),indent=2))
