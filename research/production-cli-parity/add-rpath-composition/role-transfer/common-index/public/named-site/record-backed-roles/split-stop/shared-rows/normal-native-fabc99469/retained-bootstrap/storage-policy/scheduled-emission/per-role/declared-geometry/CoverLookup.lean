import Patchelf.Elf.Validate

namespace Patchelf.Research.ProductionInsertion
open Elf

private theorem fold_none_iff (n : Nat) (p : ∀ i, i<n → Bool) :
    (n.fold (fun i hi (acc : Option Nat) =>
      match acc with | some _ => acc | none => if p i hi then none else some i) none) = none ↔
    ∀ i hi, p i hi = true := by
  have last (acc : Option Nat) (k : Nat) (b : Bool) :
      (match acc with | some _ => acc | none => if b then none else some k) = none ↔
        acc = none ∧ b = true := by cases acc <;> cases b <;> simp
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.fold_succ,last]
    have prev := ih (fun i hi => p i (Nat.lt_succ_of_lt hi))
    constructor
    · rintro ⟨old,end_⟩ j hj
      by_cases h : j<n
      · exact (prev.mp old) j h
      · have : j=n := by omega
        subst j; exact end_
    · intro all
      exact ⟨prev.mpr (fun i hi => all i (by omega)),all n (by omega)⟩

theorem coverage_lookup (e : ElfFile) :
    firstOutOfLoadSection e = none ↔ e.sectionFileInSomePtLoad := by
  simpa only [firstOutOfLoadSection, ElfFile.sectionFileInSomePtLoad, decide_eq_true_eq] using
    (fold_none_iff e.sections.size fun i hi => decide (e.sectionInSomePtLoad i hi))

end Patchelf.Research.ProductionInsertion
