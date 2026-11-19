import PathOrderProjection
import StrippedPathMeaning
import TrailingRestoration

namespace ElfDenotation.PathOrderProjection
open Growth LocalRoles RoleCore NameOnly.RuntimeCore DirectSpecification RequestedEffects
open UsefulConstruction StrippedRemoval TrailingReactivation

/-- Decode the actual last row's source string, retaining all earlier occurrence meanings. -/
private theorem source_shape (before : DirectBoundary.Boundary src) (g : Resources before kept last)
    (mode : PathMode) (tag : last.1.val = mode.tag)
    (name : readText src before.image.dynamic.pool.offset before.image.dynamic.pool.size last.2.1.val = .ok text) :
    ∃ preceding, entriesMeaning before.image = preceding ++ [pathEntry mode text] ∧
      ∀ e ∈ preceding, isPath e = false := by
  let decode := SharedDynamicFormat.decodeEntry src before.image.dynamic.pool
  have full := NeededSourceFacts.source_entries before
  change before.image.dynamic.rows.mapM decode = .ok before.image.dynamic.entries at full
  rw [g.rows, List.mapM_append] at full
  have kind : stringTag last.1.val = true := by rw [tag]; cases mode <;> decide
  have lastRead : decode last = .ok ⟨last,some text⟩ := by
    simp [decode, SharedDynamicFormat.decodeEntry, kind, name, Bind.bind, Except.bind, Pure.pure, Except.pure]
  cases prefixRead : kept.mapM decode with
  | error err => simp [prefixRead, Bind.bind, Except.bind] at full
  | ok entries =>
    simp [prefixRead,lastRead,Bind.bind,Except.bind,Pure.pure,Except.pure] at full
    refine ⟨entries.map entryMeaning, ?_, ?_⟩
    · simp [entriesMeaning, ←full, entryMeaning, pathEntry, tag]
    · intro e member
      obtain ⟨original, inside, rfl⟩ := List.mem_map.mp member
      have rowsEq := (entries_sound prefixRead).1
      have mem : original.row ∈ kept := rowsEq ▸ List.mem_map_of_mem inside
      have nonpath := g.unique original.row mem
      simp [isPath,entryMeaning,nonpath.1,nonpath.2]

/-- Remove and reactivate through the actual reader/writer, and compare against the
    existing prepend specification projected to the same two ordered questions. -/
theorem restored_observation (before : DirectBoundary.Boundary src)
    (source : DirectBoundary.readBoundary src = .ok before) (g : Resources before kept last)
    (mode : PathMode) (tag : last.1.val = mode.tag)
    (name : readText src before.image.dynamic.pool.offset before.image.dynamic.pool.size last.2.1.val = .ok text) :
    ∃ current old middle, remove src = .ok current ∧ activate current mode text = .ok src ∧
      meaning src = .ok old ∧ meaning current = .ok middle ∧
      observe old = observe (pathMeaning (some (mode,text)) middle) := by
  obtain ⟨preceding,shape,absent⟩ := source_shape before g mode tag name
  obtain ⟨current,built,_,read,_⟩ := remove_useful source g
  have original : meaning src = .ok (entriesMeaning before.image) := by
    simp [meaning, read, entriesMeaning, Except.map]
  obtain ⟨old,dst,oldRead,removed,newRead⟩ := meaning_useful source g
  have same := Except.ok.inj (oldRead.symm.trans original)
  subst old
  have target := Except.ok.inj (removed.symm.trans built)
  subst dst
  have restore := restore_trailing before source g mode tag name
  have actual : activate current mode text = .ok src := by simpa [built,Bind.bind,Except.bind] using restore
  have filtered : preceding.filter (fun e => !isPath e) = preceding :=
    List.filter_eq_self.mpr fun e he => by simp [absent e he]
  have middle : pathMeaning none (entriesMeaning before.image) = preceding := by
    rw [StrippedRemoval.pathMeaning_none,shape,List.filter_append]
    change preceding.filter (fun e => !isPath e) ++ _ = preceding
    cases mode <;> simp [filtered,pathEntry,PathMode.tag]
  refine ⟨current,_,preceding,built,actual,original,middle ▸ newRead,?_⟩
  rw [shape]
  simpa using (restore_position mode text preceding [] (by simpa using absent)).symm

end ElfDenotation.PathOrderProjection
