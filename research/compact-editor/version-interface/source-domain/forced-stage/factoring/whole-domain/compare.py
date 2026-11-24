"""Check both wheel constructors in one kernel environment from the frozen source bodies."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
FACTOR = HERE.parent
STAGE = FACTOR.parent
ROOT = next(p for p in HERE.parents if (p / ".git").exists())
PREVIOUS = "17a7758c6246e5c957ad0e0f6ba84891bc253aef"
SELECTED = "b654e9d68aa0f36e7c410f9a44505600e52ea690"

def git(rev, name):
    return sp.check_output(["git", "-C", ROOT, "show", f"{rev}:{name}"], text=True)

def body(s, begin, end=None):
    a = s.index(begin)
    return s[a:] if end is None else s[a:s.index(end, a)]

def check(editor, proof_path):
    proofs = editor / "proofs"
    receipt = json.loads((FACTOR / "receipts.json").read_text())
    for name, expected in receipt["candidate_source_sha256"].items():
        assert hashlib.sha256((proofs / name).read_bytes()).hexdigest() == expected, name
    if not proof_path:
        paths = sp.check_output(["lake","-d","proofs","env","printenv","LEAN_PATH"],cwd=editor,text=True)
        proof_path = os.pathsep.join(str((editor / part).resolve()) for part in paths.strip().split(os.pathsep))
    with TemporaryDirectory(prefix="patchelf-wheel-domain-") as tmp:
        w = Path(tmp)
        for name in ("SourceFile","Complete","NeededGeometry","NeededOperands","ResidentNames"):
            (w/(name+".lean")).write_text(git(PREVIOUS,"editor/proofs/"+name+".lean"))
        for f in [*STAGE.glob("*.lean"),STAGE.parent/"forced-geometry/ForcedGeometry.lean",
                  *(STAGE.parent/"growing-needed"/(n+".lean") for n in ("WheelDirectory","WheelOperands","WheelStage"))]:
            shutil.copy(f,w/f.name)
        sp.run(["patch","--fuzz=0","-s","-p1","-i",FACTOR/"strong-first.patch"],cwd=w,check=True)
        src=lambda n:(w/(n+".lean")).read_text()
        for m in ("Compound","WheelFile","ForceStage","ForcedGeometry","ProjectedPath","FileRealization"):
            assert src(m)==(proofs/(m+".lean")).read_text(),m
        prior_dir=src("WheelDirectory").replace("import SourceFile\n","import VersionFields\n")
        assert prior_dir==(proofs/"WheelDirectory.lean").read_text()
        prior_shape=body(src("NeededGeometry"),"def shape","\n\n")
        assert prior_shape in (proofs/"NeededGeometry.lean").read_text()
        readers=src("WheelOperands")
        old=src("NeededOperands")
        moved=body(old,"private def emptyPool","private def headArea")+body(old,"private def held","def newNeeded")
        readers=body(readers,"open Editor").replace("open private held emptyPool from NeededOperands\nnamespace Wheel\n",
            "namespace PriorReaders\nopen Wheel\n"+moved.replace("private def","def")
            +"deriving instance DecidableEq for Operand\ndef priorDecidable : DecidableEq Operand := inferInstance\n")
        readers=readers.replace("end Wheel","end PriorReaders")
        first_stage=body(src("PathConstruction"),"open Editor").replace("open private objectsAfter from SourceFile","open FitPath")
        first_stage=first_stage.replace("namespace FitPath\n","namespace PriorFit\n"
            +body(src("SourceFile"),"private theorem objectsAfter","def prediction")).replace("end FitPath","end PriorFit")
        second_stage=src("WheelStage")
        selected_second=(proofs/"WheelStage.lean").read_text()
        assert body(second_stage,"def requested","theorem chosenNames") == body(selected_second,"def requested","theorem chosenNames")
        assert body(second_stage,"def Delivered","/-- Predict") == body(selected_second,"def Delivered","/-- Predict")
        assert "deriving instance DecidableEq for Operand" in old
        common=body(second_stage,"open Editor","def requested").replace("open private held from NeededOperands\n","")
        common=common.replace("namespace Wheel","open CommandLaw\nnamespace Wheel\nlocal instance : DecidableEq Operand := PriorReaders.priorDecidable")
        second=body(second_stage,"def second","end Wheel").replace("def second","def oldSecond")
        second=second.replace("← operands src ws fresh","← PriorReaders.operands src ws fresh").replace("← held src","← PriorReaders.held src")
        first=body(src("Compound"),"def first (","end Wheel").replace("def first (","def priorFirst (").replace("FitPath.certify","PriorFit.certify")
        construct=body(src("WheelFile"),"def construct","end Wheel").replace("def construct","def oldConstruct").replace("← first src","← priorFirst src").replace("← second mid","← oldSecond mid")
        assembled="\n".join(["import WheelFile",readers,first_stage,common,second,first,construct,(HERE/"law.txt").read_text()])
        # The joined Lean module imports only the installed compact release.
        for file in w.glob("*.lean"):
            file.unlink()
        (w/"Compared.lean").write_text(assembled)
        env=dict(os.environ,LEAN_PATH=tmp+os.pathsep+proof_path)
        sp.run(["lean","-DwarningAsError=true","-o","Compared.olean","Compared.lean"],cwd=w,env=env,check=True)
        sp.run(["leanchecker","--fresh","Compared"],cwd=w,env=env,check=True)
        print("Wheel.construct_eq:",PREVIOUS,"strong-first vs",SELECTED,"selected;",len(assembled.splitlines()),"comparison lines")

if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("editor",type=Path)
    cli.add_argument("--proof-path")
    args=cli.parse_args()
    check(args.editor.resolve(),args.proof_path)
