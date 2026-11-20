import Patchelf.Elf.NeededReplacement

namespace Patchelf.Elf.NeededReplacement
/-- Outside the i386 page-role extension, the original independent stored
    index and no-cache source conditions suffice for the actual foreign editor. -/
theorem foreignReplace_useful_non_i386
    (viewed : ClassView.view src = .ok v) (other : v.linuxI386 src = false)
    (absent : (StoredNeeded.noRuntimeCache src.size).run src = .ok ((),frame))
    (resources : StoredNeeded.Useful src pairs frame) :
    ∃ dst, foreignReplace src pairs page = .ok dst ∧ StoredNeeded.Effect src dst pairs := by
  obtain ⟨dst, stored, effect, _⟩ := foreignStored_useful absent resources
  refine ⟨dst, foreignReplace_stored stored ?_ ?_, effect⟩
  · by_cases same : src == dst <;>
      simp [retainForeignOperands, same, viewed, other, bind, Except.bind, pure, Except.pure]
  · simp [checkForeignNames, viewed, other, bind, Except.bind, pure, Except.pure]

#print axioms foreignReplace_useful_non_i386
end Patchelf.Elf.NeededReplacement
