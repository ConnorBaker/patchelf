"""Compare the literal preexisting placement and file-action phase against the patched private package."""
from pathlib import Path
import subprocess
import sys
import tempfile

repo, editor = map(lambda s: Path(s).resolve(), sys.argv[1:])
rev = "6e2c9c9f83f2262b1441191a0618f1922251935f"
def inputs(module):
    old = subprocess.check_output(["git","-C",repo,"show",rev+":editor/"+module],text=True)
    return old,(editor/module).read_text()

def check(work,filename,source):
    file=work/filename
    file.write_text(source)
    subprocess.run(["lake","env","lean",file],cwd=editor,check=True)

with tempfile.TemporaryDirectory(prefix="patchelf-kept-needed-terms-") as tmp:
    work=Path(tmp)
    old,new=inputs("Editor/Dynamic.lean")
    start="private def prependBody";end="private def Image.keptOperands"
    original=old[old.index(start):old.index(end)].replace("prependBody","beforeBody")
    proof="""private theorem allPriorPlacements {v src tag names page terminal keep}
    (prior : keep = false ∨ tag ≠ 1) :
    prependBody v src tag names page terminal keep = beforeBody v src tag names page terminal keep := by
  have h : (keep && (tag == 1)) = false := by
    rcases prior with h | h
    · simp [h]
    · simp [beq_eq_false_iff_ne.mpr h]
  simp only [prependBody,beforeBody,h]
"""
    check(work,"Body.lean",new.replace(end,original+proof+"\n"+end))
    old,new=inputs("Main.lean")
    start="@[simp] private def afterInterpreterPrint";cut="  let replaced := edited";end="@[simp] private def withHeader"
    assert old[old.index(start):old.index(cut)]==new[new.index(start):new.index(cut)]
    def phase(source,name):
        return f"""private def {name} (src b pathOutput beforeReplace revision : ByteArray) (c : Command)
    (saved : List (Header.Area × ByteArray)) (previous : ByteArray → IO Unit)
    (publishing check : Bool) (paths : Option Dynamic.Names) (requested : Option ByteArray)
    (trace : Option (ByteArray → IO Unit)) : IO (Option ByteArray) := do
  let mut retired := saved
  let mut edited := revision
  let mut publish := publishing
  let mut finishName := previous
"""+source[source.index(cut):source.index(end)]
    statement="""after src b pathOutput beforeReplace revision c saved finishName publishing check paths requested trace =
    before src b pathOutput beforeReplace revision c saved finishName publishing check paths requested trace"""
    proofs="""
private theorem unflagged (h : c.keepOld = false) : TYPE := by
  cases hA : c.addNeeded.isEmpty <;>
    simp (config := {maxSteps := 100000}) only [after,before,h,hA,Bool.not_true,Bool.not_false,
      Bool.false_and,Bool.false_eq_true,ite_true,ite_false,Dynamic.prependNames]
  all_goals try rfl

private theorem noAddition (h : c.addNeeded.isEmpty = true) : TYPE := by
  simp (config := {maxSteps := 100000}) only [after,before,h,Bool.not_true,Bool.false_eq_true,
    ite_false,bne_self_eq_false,Bool.false_or]
  try rfl
""".replace("TYPE",statement)
    check(work,"Action.lean",new+"\n"+phase(old,"before")+phase(new,"after")+proofs)
