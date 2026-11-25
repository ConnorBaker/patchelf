"""Kernel-check the old Git definitions in the candidate's module, in a private directory."""
from pathlib import Path
import shutil
import os
import subprocess

BASE = "22c7383239b521b2f0cdf249ddb52704761bcda5"


def block(text, start, end):
    first = text.index(start)
    return text[first:text.index(end,first+len(start))]


def verify(root, editor, work, env):
    original = subprocess.check_output(["git","show",BASE+":editor/Editor/Dynamic.lean"],cwd=root).decode()
    runtime = (editor/"Editor/Dynamic.lean").read_text()
    oldWindows = block(original,"private def windows ","private def Image.editReads").replace("private def windows ","private def priorWindows ")
    oldRealize = block(original,"def realize (src : ByteArray)","def edit (src : ByteArray)").replace("def realize (","private def priorRealize (").replace("let ws := windows ","let ws := priorWindows ")
    end = "end Editor.Dynamic"
    assert runtime.rstrip().endswith(end)
    law = """
private theorem priorWindows_eq (v f : Image) (b : ByteArray) (ws : Writes) :
    priorWindows v f b ws = windows v f b ws := rfl

set_option maxHeartbeats 2000000 in
/-- Both exception diagnostic and final public bytes agree for every request, keep and page. -/
theorem assignment_edit_all (src : ByteArray) (req : Request) (page : Option Nat) (keep : Bool) :
    Subtype.val <$> priorRealize src req page keep = edit src req page keep := by
  simp only [edit, priorRealize, realize, assignmentWrites, priorWindows_eq]
"""
    lib = editor/".lake/build/lib/lean"
    (work/"Editor").mkdir(exist_ok=True)
    for path in (lib/"Editor").iterdir():
        dest = work/"Editor"/path.name
        if not path.name.startswith("Dynamic.") and not dest.exists():
            dest.symlink_to(path)
    (work/"Editor/Dynamic.lean").write_text(runtime[:runtime.rindex(end)]+oldWindows+oldRealize+law+end+"\n")
    module = "Editor/Dynamic"
    runenv = env | {"LEAN_PATH":os.pathsep.join(map(str,[work,lib]))}
    subprocess.run(["lean","-o",module+".olean",module+".lean"],cwd=work,env=runenv,check=True)
    subprocess.run(["leanchecker","--fresh","Editor.Dynamic"],cwd=work,env=runenv,check=True)


def verify_offers(root, editor, work, env):
    original = subprocess.check_output(["git","show",BASE+":editor/proofs/WheelStage.lean"],cwd=root).decode()
    prelude = original[:original.index("namespace Wheel")]
    prelude = "import SourceWindows\nimport WheelStage\n" + prelude
    old = block(original, "/-- Interpret", "def withNames").replace("def withWrites","private def oldWithWrites")
    # Only the proof of the source-view byte coincidence now needs the unfolded View.area.
    old = old.replace("View.source,Area.bytes","View.source,View.area,Area.bytes")
    law = """
private theorem bindVerified {p q : Prop} [Decidable p] [Decidable q] (same : p ↔ q)
    {f : PLift p → Option α} {g : PLift q → Option α} (eq : ∀ x y, f x = g y) :
    (verified p >>= f) = (verified q >>= g) := by
  by_cases yes : p
  · simpa [verified,yes,same.mp yes] using eq ⟨yes⟩ ⟨same.mp yes⟩
  · simp [verified,yes,mt same.mpr yes]

set_option maxHeartbeats 1500000 in
theorem originalOffers {α : Type} (b : ByteArray) (req : Request) (finish) :
    oldWithWrites (α := α) b req finish = withWrites b req finish := by
  unfold oldWithWrites withWrites
  apply Option.bind_congr
  rintro ⟨v,rs,support,retired,pool,original,hv,hr,hs,hc,hq⟩ _
  repeat' (apply Option.bind_congr; intro x _; cases x)
  apply bindVerified (sameSourceWindows ..)
  intros
  rfl
end Wheel
"""
    (work/"WheelCompare.lean").write_text(prelude+"namespace Wheel\n"+old+law)
    shutil.copyfile(Path(__file__).with_name("SourceWindows.lean"),work/"SourceWindows.lean")
    runenv = env | {"LEAN_PATH":os.pathsep.join(map(str,[work,editor/".lake/build/lib/lean",
        editor/"proofs/.lake/build/lib/lean",editor/"proofs/.lake/packages/batteries/.lake/build/lib/lean"]))}
    for module in ["SourceWindows","WheelCompare"]:
        subprocess.run(["lean","-DwarningAsError=true","-o",module+".olean",module+".lean"],cwd=work,env=runenv,check=True)
    subprocess.run(["leanchecker","--fresh","WheelCompare"],cwd=work,env=runenv,check=True)
