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

theorem validate_iff (e : ElfFile) :
    validateElfFile e = .ok () ↔ e.IsLoadable ∧ e.shdrSectionDisjoint ∧ e.sectionFileInSomePtLoad := by
  have cover := coverage_lookup e
  constructor
  · intro result
    unfold validateElfFile validateElfFileWithSupport at result
    simp only [Bool.false_eq_true,if_false] at result
    repeat' (split at result <;> try contradiction)
    all_goals simp_all
    constructor <;> assumption
  · rintro ⟨l,sh,cov⟩
    simp [validateElfFile,validateElfFileWithSupport,l.toIsValid,l.sections_nonoverlapping,sh,l.pt_interp_agrees,l.pt_dynamic_agrees,
      l.segment_congruent,cover.mpr cov]

theorem parseLoadable_iff (bs : ByteArray) : (parseLoadable bs).isOk = true ↔ IsLoadableBytes bs := by
  unfold parseLoadable IsLoadableBytes
  cases parsed : parse bs with
  | error => change false = true ↔ False; simp
  | ok pe =>
    simp only [Bind.bind, Except.bind]
    by_cases load : pe.elf.IsLoadable
    · by_cases sh : pe.elf.shdrSectionDisjoint <;> by_cases cov : pe.elf.sectionFileInSomePtLoad <;>
        simp [load,sh,cov] <;> rfl
    · rw [dif_neg load]
      simp only [load,false_and,iff_false]
      intro success
      by_cases h : ¬pe.elf.sectionsNonOverlapping
      · rw [if_pos h] at success; cases success
      rw [if_neg h] at success
      by_cases h : ¬pe.elf.ptInterpAgreement
      · rw [if_pos h] at success; cases success
      rw [if_neg h] at success
      by_cases h : ¬pe.elf.ptDynamicAgreement
      · rw [if_pos h] at success; cases success
      rw [if_neg h] at success
      by_cases h : ¬pe.elf.segmentCongruence
      · rw [if_pos h] at success; cases success
      rw [if_neg h] at success
      cases success

end Patchelf.Research.ProductionInsertion
#print axioms Patchelf.Research.ProductionInsertion.coverage_lookup
#print axioms Patchelf.Research.ProductionInsertion.validate_iff
#print axioms Patchelf.Research.ProductionInsertion.parseLoadable_iff
