import Affine
open Editor Header
namespace Affine
private theorem rounded (start alignment n : Nat) : start ≤ firstFree [] start alignment n := by
  let a := max 1 alignment
  have pos : 0 < a := by dsimp [a]; omega
  have h := Nat.mod_add_div (start+a-1) a
  have r := Nat.mod_lt (start+a-1) pos
  rw [Nat.mul_comm a _] at h
  change start ≤ (start+a-1)/a*a
  omega
private theorem ends (xs : List Entry) (m : Nat) :
    let endVA := xs.foldl (fun n p => max n (p.va+p.extent)) m
    m ≤ endVA ∧ ∀ p ∈ xs, p.va ≤ endVA := by
  induction xs generalizing m with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨bound,rest⟩ := ih (max m (p.va+p.extent))
    refine ⟨Nat.le_trans (Nat.le_max_left ..) bound,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|inside
    · exact Nat.le_trans (Nat.le_add_right ..) (Nat.le_trans (Nat.le_max_right ..) bound)
    · exact rest x inside
/-- With the default page, neither affine choice inserts a LOAD before an existing LOAD. -/
theorem defaultCut (loads : List Entry) (base eof alignment jointSize size separate : Nat) (together : Prop) [Decidable together] :
    let endVA := loads.foldl (fun n p => max n (p.va+p.extent)) 0
    let offset := firstFree [] (max (base+eof) endVA) alignment jointSize-base
    let va := if together then base+(if together then offset else separate) else firstFree [] endVA alignment size
    loads.find? (fun p => va < p.va) = none := by
  dsimp only
  apply List.find?_eq_none.mpr
  intro p member
  have bound := (ends loads 0).2 p member
  have hi := rounded (max (base+eof) (loads.foldl (fun n p => max n (p.va+p.extent)) 0)) alignment jointSize
  have lo := rounded (loads.foldl (fun n p => max n (p.va+p.extent)) 0) alignment size
  by_cases h : together <;> simp only [h,↓reduceIte,decide_eq_true_eq,Nat.not_lt] <;> omega
end Affine
