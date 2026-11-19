import SharedLoadGeometry

namespace ElfDenotation.MappedGrowth
open Growth Growth.FormatSpec NameOnly.RuntimeCore SharedLoadGeometry

/-- Extending a file-backed LOAD at either end keeps the file origin of each old address. -/
structure Extension (old new : Program) : Prop where
  low : new.address.val ≤ old.address.val
  high : old.address.val + old.fileSize.val ≤ new.address.val + new.fileSize.val
  affine : new.offset.val + old.address.val = old.offset.val + new.address.val

/-- The observed interval misses the portions newly backed at each end.
The strict/open endpoint distinction matters for zero-length queries. -/
def missesGrowth (old new : Program) (address width : Nat) : Prop :=
  (new.address.val = old.address.val ∨ (address+width ≤ new.address.val ∧ address < new.address.val) ∨ old.address.val ≤ address) ∧
  (old.address.val+old.fileSize.val = new.address.val+new.fileSize.val ∨
    address+width ≤ old.address.val+old.fileSize.val ∨
    (new.address.val+new.fileSize.val ≤ address ∧ new.address.val+new.fileSize.val < address+width))

private theorem candidates (kind : new.kind = old.kind) (e : Extension old new)
    (away : missesGrowth old new address width) :
    candidate address width new = candidate address width old := by
  unfold candidate
  rw [kind]
  obtain ⟨lo,hi⟩ := away
  obtain ⟨lower,upper,_⟩ := e
  by_cases tag : old.kind.val = 1
  swap
  · simp [beq_eq_false_iff_ne.mpr tag]
  simp [tag]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Transport the actual selector through a list of file-backed LOAD extensions.
The rows can grow in opposite directions. Foreign program kinds have no mapping effect. -/
theorem mapped (ps qs : List Program)
    (extensions : List.Forall₂ (fun p q => q.kind = p.kind ∧ (p.kind.val = 1 →
      Extension p q ∧ missesGrowth p q address width)) ps qs) :
    ElfDenotation.mapped (segments qs) address width =
      ElfDenotation.mapped (segments ps) address width := by
  rw [mapped_offsets, mapped_offsets]
  apply congrArg uniqueOffset
  induction extensions with
  | nil => rfl
  | @cons p q _ _ pair tail ih =>
    obtain ⟨same, loads⟩ := pair
    simp only [mappingOffsets, List.filter_cons] at *
    by_cases load : p.kind.val = 1
    · obtain ⟨ext,away⟩ := loads load
      rw [candidates same ext away]
      split
      · rename_i selected
        simp only [candidate, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at selected
        have := ext.affine
        have := ext.low
        simp only [List.map_cons, List.cons.injEq, ih, and_true]
        omega
      · exact ih
    · simp [candidate, same, load, ih]

end ElfDenotation.MappedGrowth
