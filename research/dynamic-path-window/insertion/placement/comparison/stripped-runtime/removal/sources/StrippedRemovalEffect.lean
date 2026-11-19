import StrippedRemoval
open ElfDenotation
namespace ElfDenotation.StrippedRemoval
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore UsefulConstruction SharedLoadGeometry GapInsertion TrailingPathRemoval
open SharedDynamicFormat

/-- Delete the path entries from the interpreted list. Allocation and file positions
are absent from this operation on meaning. -/
def retained (r : DynamicRow) : Bool := r.1.val != 15 && r.1.val != 29

private theorem references_drop (before : DirectBoundary.Boundary src) (g : Resources before kept last) :
    references dynamicOwners before.image.dynamic.rows = references dynamicOwners kept := by
  have none : (registry dynamicOwners).lookup last.1.val = none := by
    rcases g.path with p|p <;> rw [p] <;> decide
  simp [references,g.rows,rowReferences_eq,none]

theorem effect (before : DirectBoundary.Boundary src) (g : Resources before kept last) :
    ∃ dst, TrailingPathRemoval.construct src before = .ok dst ∧ dst.size = src.size ∧
      runtime dst = .ok ⟨before.image.dynamic.rows.filter retained, before.image.dynamic.pool,
        before.image.dynamic.entries.filter (retained ·.row)⟩ := by
  obtain ⟨dst,built,sz,head,ps,dyn,frame⟩ := runtime_rows before g
  have sourceDecode := SharedDynamicFormat.decode_sound dynamicOwners (NeededSourceFacts.source_payload before)
  obtain ⟨owners,old,mapped,off⟩ := decodePool_sound dynamicOwners sourceDecode.2.1
  have fields := mapExtent_fields mapped
  let fresh : Extent dst before.image.programs := ⟨old.address,old.offset,old.size,old.noWrap,old.mapping,sz ▸ old.fits⟩
  have read := mapExtent_complete fresh
  change mapExtent dst before.image.programs old.address old.size = .ok fresh at read
  rw [fields.1,fields.2] at read
  have choice : ownerValues dynamicOwners poolOwner kept = .ok (some (before.image.dynamic.pool.address,before.image.dynamic.pool.size)) := by
    simpa only [ownerValues,references_drop before g] using owners
  have pool : decodePool dynamicOwners dst before.image.programs kept = .ok before.image.dynamic.pool := by
    simp only [decodePool,choice,read,Bind.bind,Except.bind,Pure.pure,Except.pure,fresh,off]
  have keptRows : before.image.dynamic.rows.filter retained = kept := by
    rw [g.rows,List.filter_append,List.filter_eq_self.mpr (fun r m => by simpa [retained] using g.unique r m)]
    rcases g.path with p|p <;> simp [retained,p]
  have oldEntries := List.mapM_eq_ok_iff_forall₂.mp sourceDecode.2.2
  have filtered := List.rel_filter (p := retained) (q := fun e => retained e.row)
    (fun r e h => by change retained r = true ↔ retained e.row = true; rw [(NeededSourceFacts.decodeEntry_grounded h).1]) oldEntries
  rw [keptRows] at filtered
  have entries := decodeEntries_transport (target := dst) (targetPool := before.image.dynamic.pool)
    (List.mapM_eq_ok_iff_forall₂.mpr filtered) (fun i t ht => by
      apply readText_shift _ _ _ _ _ _ i t ht (by rfl)
      · rw [sz,←off,←fields.2]; exact old.fits
      · intro j
        apply frame
        rcases g.pool with h|h <;> have := j.isLt <;> omega)
  refine ⟨dst,built,sz,?_⟩
  simp only [runtime,head,ps,SharedDynamicFormat.decode,dyn,pool,entries,keptRows,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem admits {before : DirectBoundary.Boundary src} (g : Resources before kept last) :
    ∃ choice, admit before = .ok choice := by
  have shape : (last.1.val = 15 ∨ last.1.val = 29) ∧
      ∀ r ∈ kept.reverse.reverse, r.1.val ≠ 15 ∧ r.1.val ≠ 29 := by simpa using And.intro g.path g.unique
  have layout := And.intro g.header (And.intro g.pht g.pool)
  generalize rev : before.image.dynamic.rows.reverse = revRows
  have reversed : revRows = last :: kept.reverse := by rw [←rev,g.rows]; simp
  subst revRows
  unfold admit
  split
  next h => simp only [reversed,List.cons_ne_nil] at h
  next a l eq =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj (eq.symm.trans reversed)
    simp only [List.reverse_reverse] at shape ⊢
    rw [dite_eq_left shape,dite_eq_left layout]
    exact ⟨_,rfl⟩

/-- Source-only success for the public executable. Both runtime interpretations start from the file header. -/
theorem remove_useful (source : DirectBoundary.readBoundary src = .ok before) (g : Resources before kept last) :
    ∃ dst, remove src = .ok dst ∧ dst.size = src.size ∧ runtime src = .ok before.image.dynamic ∧
      runtime dst = .ok ⟨before.image.dynamic.rows.filter retained, before.image.dynamic.pool,
        before.image.dynamic.entries.filter (retained ·.row)⟩ := by
  obtain ⟨a,accepted⟩ := admits g
  obtain ⟨dst,built,sz,read⟩ := effect before g
  refine ⟨dst,?_,sz,?_,read⟩
  · simp only [remove,source,accepted,built,Bind.bind,Except.bind]
  · simp only [runtime,(source_row_stages before).1,before.programsRead,Bind.bind,Except.bind]
    exact NeededSourceFacts.source_payload before

end ElfDenotation.StrippedRemoval
