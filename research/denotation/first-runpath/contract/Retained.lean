import Editor.Dynamic
import Batteries.Tactic.OpenPrivate

open Editor.Dynamic
open private Image Image.keptOperands image from Editor.Dynamic

namespace FirstPathContract

/-- Skipping either possible site of insertion only removes from the original order. -/
private theorem skip_sublist (v : Image) (n : Nat) (terminal : Bool) :
    (Image.keptOperands v n terminal).Sublist (Image.keptOperands v 0 false) := by
  cases terminal <;> simp only [Image.keptOperands, Bool.false_eq_true, ite_false,
    ite_true, List.drop_zero] <;> apply List.Sublist.filterMap
  · exact List.drop_sublist _ _
  · exact List.take_sublist _ _

/-- The published insertion contract retains the complete original numeric projection
    as a subsequence, including DT_VERDEF and DT_FINI whenever present. -/
theorem retained_sublist {src out tag names terminal before after}
    (law : Prepended src out tag names terminal)
    (original : retainedOperands src = .ok before)
    (emitted : retainedOperands out = .ok after) : before.Sublist after := by
  obtain ⟨_, vals, _, _, hs, hf⟩ := law
  have eq := Except.ok.inj (hs.symm.trans original)
  subst vals
  cases hv : image out with
  | error e => simp [retainedOperands, hv, bind, Except.bind] at emitted
  | ok v =>
    simp [retainedOperands, hv, bind, Except.bind, pure, Except.pure] at hf emitted
    simpa only [← hf, ← emitted] using (skip_sublist v names.length terminal)

end FirstPathContract

def main (args : List String) : IO Unit := do
  let [src, out] := args | throw (IO.userError "expected original and edited ELF")
  let addresses := fun file => do
    let rows ← IO.ofExcept (retainedOperands (← IO.FS.readBinFile file))
    return rows.filterMap fun (tag, val) => if tag == 0x6ffffffc then some val else none
  let [old] ← addresses src | throw (IO.userError "expected one original DT_VERDEF")
  let [fresh] ← addresses out | throw (IO.userError "expected one emitted DT_VERDEF")
  if old == fresh then throw (IO.userError "DT_VERDEF did not move")
  IO.println s!"{old} -> {fresh}"
