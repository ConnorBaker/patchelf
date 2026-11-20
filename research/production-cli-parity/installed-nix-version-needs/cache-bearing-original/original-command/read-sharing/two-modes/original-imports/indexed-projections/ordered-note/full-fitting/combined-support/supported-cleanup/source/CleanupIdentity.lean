import CleanupEnroll
open Patchelf.Elf ClassView StoredNeeded MappedPathSet
namespace CleanupProof
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
private theorem fallback_bind (x : Except String α) (k : α → Except String ByteArray) (out : ByteArray)
    (fixed : ∀ a, (k a).toOption.getD out = out) :
    (x >>= k).toOption.getD out = out := by
  cases x with
  | error e => rfl
  | ok a => exact fixed a

theorem cleanup_fixed (original current : ByteArray) (before target : PathNameSource)
    (oldPools newPools : List (PathNameRole × Span))
    (fresh : pathNameSource current = .ok (some target))
    (oldRead : pools original before = .ok oldPools)
    (newRead : pools current target = .ok newPools)
    (blocked : ∀ op ∈ oldPools, ∀ tag index, (tag,index) ∈ op.1.rows → pathTag tag = true →
      ∀ old, (StringTable.mk op.1.pool).lookup index = some old →
        ∀ i, i < old.size → (current[op.2.pos+index+i]? == old[i]?) = false)
    (noCopy : ∀ pair ∈ oldPools.zip newPools, ∀ tag index,
      (tag,index) ∈ pair.1.1.rows → pathTag tag = true → ∀ old,
      (StringTable.mk pair.1.1.pool).lookup index = some old →
      (pair.2.1.pool.extract index (index+old.size+1) == old.push 0) = false) :
    (cleanup original before current).toOption.getD current = current := by
  simp only [cleanup,fresh,bind,Except.bind,pure,Except.pure]
  split
  · rfl
  · apply fallback_bind
    intro plan
    apply fallback_bind
    intro objects
    simp only [newRead,bind,Except.bind,pure,Except.pure]
    apply fallback_bind
    intro reads
    apply fallback_bind
    intro reads
    apply fallback_bind
    intro reads
    simp only [oldRead,newRead,bind,Except.bind,pure,Except.pure]
    suffices fixed : ((do
      let os ← oldOccurrences oldPools
      let os ← copiedOccurrences oldPools newPools os
      let words ← scan current reads os
      DynamicRows.write current words reads).toOption.getD current) = current by
      simp only [oldOccurrences,copiedOccurrences,scan] at fixed
      by_cases len : (oldPools.length == newPools.length) = true
      all_goals
        simp only [len,↓reduceIte,bind_assoc,pure_bind,bind_pure] at fixed
        simpa only [len,↓reduceIte,bind,Except.bind,pure,Except.pure] using fixed
    obtain ⟨os,old,all⟩ := old_blocked oldPools current blocked
    have copied := copied_none oldPools newPools os noCopy
    have scanned := scan_empty current reads os (fun old area member i hi => .inl (all old area member i hi))
    simp only [old,copied,scanned,bind,Except.bind,pure,Except.pure]
    by_cases license : Licensed current [] reads <;> simp [DynamicRows.write,license,emit,pure,Except.pure,throw,throwThe,Except.toOption,Option.getD]
end CleanupProof
#print axioms CleanupProof.cleanup_fixed
