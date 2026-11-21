import Patchelf.Elf.PathRoleRequest
open Patchelf.Elf.ClassView
namespace PathPosition

/-- A right inverse for an explicitly present SET at the ordered path/nonpath observer. -/
theorem realize (rows : Array (Nat × α)) (mode : pathTag tag) (value : α) :
    let target := (observePathRole rows).setPath tag value false
    observePathRole (target.retained ++ target.paths) = target := by
  simp [observe_eq,PathRoleValue.setPath,Array.filter_filter,mode]
  rw [Array.filter_eq_empty_iff.mpr (by simp)]; rfl

/-- Every representative of a retained pathless sequence and one requested path. -/
theorem representatives (rows keep : Array (Nat × α)) (mode : pathTag tag) (value : α)
    (clean : ∀ x ∈ keep, ¬pathTag x.1) :
    observePathRole rows = ⟨keep,#[(tag,value)]⟩ ↔
      ∃ left right, rows = left.push (tag,value) ++ right ∧ left ++ right = keep := by
  simp only [observe_eq, PathRoleValue.mk.injEq]
  constructor
  · rintro ⟨ret,paths⟩
    obtain ⟨left,right,rfl,l,_,r⟩ := (Array.filter_eq_push_iff (ys := #[]) (a := (tag,value))).mp paths
    refine ⟨left,right,rfl,?_⟩
    have hl := Array.filter_eq_empty_iff.mp l
    simpa [Array.filter_append,mode,
      Array.filter_eq_self.mpr (show ∀ x ∈ left, !pathTag x.1 by simpa using hl),
      Array.filter_eq_self.mpr (show ∀ x ∈ right, !pathTag x.1 by simpa using r)] using ret
  · rintro ⟨left,right,rfl,rfl⟩
    simp only [Array.mem_append, or_imp, forall_and] at clean
    obtain ⟨l,r⟩ := clean
    simp [Array.filter_append,mode,Array.filter_eq_empty_iff.mpr l,Array.filter_eq_empty_iff.mpr r,
      Array.filter_eq_self.mpr (show ∀ x ∈ left, !pathTag x.1 by simpa using l),
      Array.filter_eq_self.mpr (show ∀ x ∈ right, !pathTag x.1 by simpa using r)]

/-- Applying the characterization directly to the existing present-SET consumer carries
no extra premise on the original, even when it has zero or multiple path occurrences. -/
theorem set_iff (old rows : Array (Nat × α)) (mode : pathTag tag) (value : α) :
    observePathRole rows = (observePathRole old).setPath tag value false ↔
      ∃ left right, rows = left.push (tag,value) ++ right ∧
        left ++ right = (observePathRole old).retained := by
  apply representatives rows _ mode value
  simp [observe_eq]

#print axioms set_iff
#print axioms realize
#print axioms representatives
end PathPosition
