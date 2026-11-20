import DirectStop
namespace Patchelf.Elf.ClassView.RuntimePathStop
open StoredNeeded StoredRunpath

/-- Original numeric roots and byte ownership imply public pure removal success,
fresh interpretation of both owners, and byte identity on a repeated edit. -/
theorem useful_remove_again (reading : read src = .ok r)
    (admission : r.rows.all DynamicRows.retained = true ∨
      Licensed src (r.words src) (r.frame src)) :
    ∃ out, remove src = .ok out ∧ read out = .ok {r with rows := r.rows.filter DynamicRows.retained} ∧
      remove out = .ok out := by
  have finish {out : ByteArray} (done_ : remove src = .ok out)
      (fresh : read out = .ok {r with rows := r.rows.filter DynamicRows.retained}) :
      ∃ out, remove src = .ok out ∧ read out = .ok {r with rows := r.rows.filter DynamicRows.retained} ∧
        remove out = .ok out := by
    refine ⟨out,done_,fresh,?_⟩
    have all_ : (r.rows.filter DynamicRows.retained).all DynamicRows.retained = true :=
      List.all_eq_true.mpr fun x hx => (List.mem_filter.mp hx).2
    unfold remove
    rw [fresh]; change (if (r.rows.filter DynamicRows.retained).all DynamicRows.retained then _ else _) = _
    rw [if_pos all_]; rfl
  by_cases absent : r.rows.all DynamicRows.retained = true
  · apply finish (out := src)
    · unfold remove; rw [reading]; change (if r.rows.all DynamicRows.retained then _ else _) = _
      rw [if_pos absent]; rfl
    · simpa only [List.filter_eq_self.mpr (List.all_eq_true.mp absent)] using reading
  · have lic := admission.resolve_left absent
    have existsPrefix := prefix_from_rows src r (read_parts reading).2.1
    let witness : Plan src := ⟨r,reading,lic,((prefix? src (r.words src) (r.frame src) r.head
      (r.rows.filter DynamicRows.retained)).get existsPrefix).down⟩
    apply finish (out := witness.output)
    · unfold remove; rw [reading]; change (if r.rows.all DynamicRows.retained then _ else _) = _
      rw [if_neg absent]; change (if Licensed src (r.words src) (r.frame src) then _ else _) = _
      rw [if_pos lic]; rfl
    · exact witness.fresh
end Patchelf.Elf.ClassView.RuntimePathStop
#print axioms Patchelf.Elf.ClassView.RuntimePathStop.useful_remove_again
