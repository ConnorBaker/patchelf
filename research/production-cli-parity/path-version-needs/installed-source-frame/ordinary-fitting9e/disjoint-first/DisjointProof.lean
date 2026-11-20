import Dirty
namespace VersionSupport
open Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded
private def precise (src : ByteArray) (ws : Words) :
    Except String ((s : Span) → Except String (PLift (physical src ws s))) := do
  if base : Licensed src ws [] then
    let dirty := changes src ws
    return fun s => do
      if fits : s.pos+s.len ≤ src.size ∧ ∀ p ∈ dirty, ¬(s.pos ≤ p ∧ p < s.pos+s.len) then
        return ⟨(clear_iff base s).mpr fits⟩
      else throw "unlicensed original version read"
  else throw "incompatible source scalar writes"

theorem disjoint_first_exact (src : ByteArray) (ws : Words) : licensedCell src ws = precise src ws := by
  unfold licensedCell precise
  by_cases base : Licensed src ws []
  · simp only [base,dite_true]
    congr 1
    funext s
    by_cases pass : s.pos+s.len ≤ src.size ∧ Apart ws s
    · have frame : physical src ws s := by
        refine ⟨base.1,?_⟩
        intro area member
        obtain rfl : area=s := List.mem_singleton.mp member
        refine ⟨pass.1,?_⟩
        intro w hw j lo hi
        have boundary := pass.2 w hw
        have valid := j.isLt
        omega
      have allowed := (clear_iff base s).mp frame
      rw [dif_pos pass,dif_pos allowed]
    · simp [pass,bind,Except.bind,pure,Except.pure]
  · simp [base]
end VersionSupport
#print axioms VersionSupport.disjoint_first_exact
