import NameSourceQualifier
import NameWalk
import FinalUseful
namespace Patchelf.Elf.ClassView.RuntimePathStop
open StoredNeeded StoredRunpath

/-- Original ELF reads, permitted writes and source-indexed mapped table
    observations identify the emitted file, its retained rows, its successful
    reopened symbol names and the result of a second removal. -/
theorem nameRemoval (reading : read src = .ok r) (inputs : NameEvidence src r) :
    ∃ dst names, remove src = .ok dst ∧ read dst = .ok {r with rows := r.rows.filter DynamicRows.retained} ∧
      pathSymbolNames src = .ok (some names) ∧ pathSymbolNames dst = .ok (some names) ∧ remove dst = .ok dst := by
  cases inputs with
  | absent absent names seen =>
    have runs : remove src = .ok src := by
      unfold remove
      rw [reading]
      change (if r.rows.all DynamicRows.retained then _ else _) = _
      rw [if_pos absent]; rfl
    obtain ⟨dst,first,after,again⟩ := useful_remove_again reading (Or.inl absent)
    have eq : dst = src := Except.ok.inj (first.symm.trans runs)
    exact ⟨dst,names,first,after,seen,eq ▸ seen,again⟩
  | edit present lic w =>
    have runs : remove src = .ok (emit src (r.words src)) := by
      unfold remove
      rw [reading]
      change (if r.rows.all DynamicRows.retained then _ else _) = _
      rw [if_neg present]
      change (if Licensed src (r.words src) (r.frame src) then _ else _) = _
      rw [if_pos lic]; rfl
    obtain ⟨dst,first,after,again⟩ := useful_remove_again reading (Or.inr lic)
    have eq : dst = emit src (r.words src) := Except.ok.inj (first.symm.trans runs)
    obtain ⟨names,initial,final⟩ := NameWalk.symbols_of_steps w.roots.source w.roots.output w.sections w.worlds
    exact ⟨dst,names,first,after,initial,eq ▸ final,again⟩

theorem qualified_name_removal (hit : (qualifyNames counts src).isOk = true) :
    ∃ r dst names, read src = .ok r ∧ remove src = .ok dst ∧
      read dst = .ok {r with rows := r.rows.filter DynamicRows.retained} ∧
      pathSymbolNames src = .ok (some names) ∧ pathSymbolNames dst = .ok (some names) ∧ remove dst = .ok dst := by
  cases q : qualifyNames counts src with
  | error why => simp [q,Except.isOk,Except.toBool] at hit
  | ok result =>
    obtain ⟨r,⟨seen⟩,inputs⟩ := result
    obtain ⟨dst,names,runs,readback,original,preserved,again⟩ := nameRemoval seen inputs
    exact ⟨r,dst,names,seen,runs,readback,original,preserved,again⟩
end Patchelf.Elf.ClassView.RuntimePathStop
#print axioms Patchelf.Elf.ClassView.RuntimePathStop.qualified_name_removal
