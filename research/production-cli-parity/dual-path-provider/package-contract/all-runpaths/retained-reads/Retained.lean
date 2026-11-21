import Package

namespace PackageRpath.Action
open Patchelf.Elf ClassView StoredNeeded

/-- On one successful construction, every reached query whose original trace
    permits these assignments reacquires its original value and trace. -/
theorem fromOriginalWithReads (r : Resources src wanted) :
    ∃ out, construct src wanted = .ok out ∧
      ∀ {α : Type} (query : Nat → Q α) {value trace},
        (query src.size).run src = .ok (value,trace) →
        Licensed src (tagWords r.r.head r.r.rows) trace →
        (query out.val.size).run out.val = .ok (value,trace) := by
  obtain ⟨out,ok,eq⟩ := fromOriginal r
  refine ⟨out,ok,?_⟩
  intro α query value trace reached license
  simp only [eq,emit_size]
  exact (query src.size).replay reached (fun _ mem => emit_read license mem)

/-- The existing cache-absence observer runs at the returned file's own size. -/
theorem retainNoRuntimeCache (r : Resources src wanted)
    (reached : (noRuntimeCache src.size).run src = .ok ((),trace))
    (permit : Licensed src (tagWords r.r.head r.r.rows) trace) :
    ∃ out, construct src wanted = .ok out ∧
      (noRuntimeCache out.val.size).run out.val = .ok ((),trace) := by
  obtain ⟨out,ok,replay⟩ := fromOriginalWithReads r
  exact ⟨out,ok,replay noRuntimeCache reached permit⟩

end PackageRpath.Action
#print axioms PackageRpath.Action.fromOriginalWithReads

#print axioms PackageRpath.Action.retainNoRuntimeCache
