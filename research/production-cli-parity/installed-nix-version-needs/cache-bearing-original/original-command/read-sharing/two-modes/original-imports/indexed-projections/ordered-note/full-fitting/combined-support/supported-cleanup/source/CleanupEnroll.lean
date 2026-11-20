import CleanupScan
namespace CleanupProof
open Patchelf.Elf ClassView StoredNeeded MappedPathSet
set_option linter.unusedSimpArgs false
set_option maxRecDepth 2048
set_option maxHeartbeats 600000

def oldOccurrences (oldPools : List (PathNameRole × Span)) : Except String (List (ByteArray × Span)) := do
  let mut occurrences := []
  for (role,area) in oldPools do
    for (tag,index) in role.rows do
      if !pathTag tag then continue
      let some old := (StringTable.mk role.pool).lookup index | continue
      occurrences := (old,⟨area.pos+index,old.size⟩)::occurrences
  return occurrences

def copiedOccurrences (oldPools newPools : List (PathNameRole × Span))
    (occurrences : List (ByteArray × Span)) : Except String (List (ByteArray × Span)) := do
  let mut occurrences := occurrences
  if oldPools.length == newPools.length then
    for ((oldRole,_),(newRole,area)) in oldPools.zip newPools do
      for (tag,index) in oldRole.rows do
        if !pathTag tag then continue
        let some old := (StringTable.mk oldRole.pool).lookup index | continue
        if newRole.pool.extract index (index+old.size+1) == old.push 0 then
          occurrences := (old,⟨area.pos+index,old.size⟩)::occurrences
  return occurrences

private theorem loop_inv (xs : List α) (init : β) (f : α → β → Except String (ForInStep β))
    (P : β → Prop) (initial : P init)
    (step : ∀ x ∈ xs, ∀ state, P state → ∃ next, f x state = .ok (.yield next) ∧ P next) :
    ∃ result, forIn xs init f = .ok result ∧ P result := by
  induction xs generalizing init with
  | nil => exact ⟨init,rfl,initial⟩
  | cons x xs ih =>
    obtain ⟨next,read,valid⟩ := step x (by simp) init initial
    obtain ⟨result,done,valid⟩ := ih next valid (fun y hy => step y (by simp [hy]))
    exact ⟨result,by simpa [List.forIn_cons,read] using done,valid⟩

private theorem loop_yield (xs : List α) (init : β) (f : α → β → Except String (ForInStep β))
    (P : β → Prop) (initial : P init)
    (step : ∀ x ∈ xs, ∀ state, P state → ∃ next, f x state = .ok (.yield next) ∧ P next) :
    ∃ result, (forIn xs init f >>= fun s => pure (ForInStep.yield s)) = .ok (.yield result) ∧ P result := by
  obtain ⟨result,read,valid⟩ := loop_inv xs init f P initial step
  exact ⟨result,by rw [read];rfl,valid⟩

theorem copied_none (oldPools newPools : List (PathNameRole × Span)) (occurrences)
    (none : ∀ pair ∈ oldPools.zip newPools, ∀ tag index,
      (tag,index) ∈ pair.1.1.rows → pathTag tag = true → ∀ old,
      (StringTable.mk pair.1.1.pool).lookup index = some old →
      (pair.2.1.pool.extract index (index+old.size+1) == old.push 0) = false) :
    copiedOccurrences oldPools newPools occurrences = .ok occurrences := by
  unfold copiedOccurrences
  split
  · simp only [pure_bind]
    rw [show forIn (oldPools.zip newPools) occurrences _ = .ok occurrences from loop_same _ _ _ (by
      intro pair pairMem
      obtain ⟨op,np⟩ := pair
      obtain ⟨role,area⟩ := op
      obtain ⟨fresh,into⟩ := np
      dsimp only
      simp only [← Array.forIn_toList,pure_bind]
      rw [loop_same _ _ _ (by
        intro row member
        obtain ⟨tag,index⟩ := row
        dsimp only
        by_cases path : pathTag tag = true
        · simp only [path,Bool.not_true,Bool.false_eq_true,↓reduceIte,pure_bind]
          cases read : (StringTable.mk role.pool).lookup index with
          | none => rfl
          | some old =>
            simp only [read,none ((role,area),(fresh,into)) pairMem tag index (by simpa using member) path old read,
              Bool.false_eq_true,↓reduceIte,pure_bind]
            rfl
        · have path : pathTag tag = false := Bool.eq_false_iff.mpr path
          simp [path,pure,Except.pure])]
      rfl)]
    rfl
  · rfl
theorem old_blocked (oldPools : List (PathNameRole × Span)) (current : ByteArray)
    (blocked : ∀ op ∈ oldPools, ∀ tag index, (tag,index) ∈ op.1.rows → pathTag tag = true →
      ∀ old, (StringTable.mk op.1.pool).lookup index = some old →
        ∀ i, i < old.size → (current[op.2.pos+index+i]? == old[i]?) = false) :
    ∃ occurrences, oldOccurrences oldPools = .ok occurrences ∧
      ∀ old area, (old,area) ∈ occurrences → ∀ i, i < old.size →
        (current[area.pos+i]? == old[i]?) = false := by
  let P (os : List (ByteArray × Span)) := ∀ old area, (old,area) ∈ os → ∀ i, i < old.size →
    (current[area.pos+i]? == old[i]?) = false
  unfold oldOccurrences
  simp only [pure_bind,bind_pure]
  apply loop_inv _ _ _ P
  · simp [P]
  ·
    intro pair member os good
    obtain ⟨role,area⟩ := pair
    simp only [← Array.forIn_toList,pure_bind]
    apply loop_yield _ _ _ P good
    intro row rmem state ih
    obtain ⟨tag,index⟩ := row
    dsimp only
    by_cases path : pathTag tag = true
    · simp only [path,Bool.not_true,Bool.false_eq_true,↓reduceIte,pure_bind]
      cases read : (StringTable.mk role.pool).lookup index with
      | none => exact ⟨state,rfl,ih⟩
      | some old =>
        refine ⟨(old,⟨area.pos+index,old.size⟩)::state,rfl,?_⟩
        intro text span mem
        rcases List.mem_cons.mp mem with eq | tail
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          exact blocked (role,area) member tag index (by simpa using rmem) path text read
        · exact ih text span tail
    · have path : pathTag tag = false := Bool.eq_false_iff.mpr path
      exact ⟨state,by simp [path,pure,Except.pure],ih⟩
end CleanupProof
