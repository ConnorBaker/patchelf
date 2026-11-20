import ReadTail
open Patchelf.Elf ClassView StoredNeeded MappedPathSet
namespace CleanupProof.Live
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
private theorem along (x : Except String α) (k : α → Except String ByteArray) (out : ByteArray)
    (fixed : ∀ a, x = .ok a → (k a).toOption.getD out = out) :
    (x >>= k).toOption.getD out = out := by
  cases x with
  | error => rfl
  | ok a => exact fixed a rfl

theorem fixed (original current : ByteArray) (before target : PathNameSource)
    (oldPools newPools : List (PathNameRole × Span)) (live : List Span) (os cs : List (ByteArray × Span))
    (fresh : pathNameSource current = .ok (some target))
    (oldRead : pools original before = .ok oldPools)
    (newRead : pools current target = .ok newPools)
    (spell : enroll target newPools [] = .ok live)
    (old : oldOccurrences oldPools = .ok os) (copied : copiedOccurrences oldPools newPools os = .ok cs)
    (blocked : ∀ text area, (text,area) ∈ cs → ∀ i, i < text.size →
      (current[area.pos+i]? == text[i]?) = false ∨ (live.any (fun r => r.pos ≤ area.pos+i && area.pos+i < r.pos+r.len)) = true) :
    (cleanup original before current).toOption.getD current = current := by
  simp only [cleanup,fresh,bind,Except.bind,pure,Except.pure]
  split
  · rfl
  · apply along; intro plan _
    apply along; intro objects _
    simp only [newRead,bind,Except.bind,pure,Except.pure]
    apply along; intro first hfirst
    have eq := enroll_append target newPools (plan.reads++[]++objects)
    rw [spell] at eq
    have firstEq : live++(plan.reads++[]++objects) = first := Except.ok.inj (eq.symm.trans (by simp only [enroll,pure_bind,bind_pure]; exact hfirst))
    apply along; intro second hsecond
    have firstKept := linked_keeps (s:=target) (init:=first) (out:=second) (by simp only [linked,pure_bind,bind_pure]; exact hsecond)
    apply along; intro reads hreads
    have secondKept := runtime_keeps (s:=target) (current:=current) (init:=second) (out:=reads) (by simp only [runtime,pure_bind,bind_pure]; exact hreads)
    simp only [oldRead,newRead,bind,Except.bind,pure,Except.pure]
    suffices endgame : ((do
      let xs ← oldOccurrences oldPools
      let xs ← copiedOccurrences oldPools newPools xs
      let words ← scan current reads xs
      DynamicRows.write current words reads).toOption.getD current) = current by
      simp only [oldOccurrences,copiedOccurrences,scan] at endgame
      by_cases len : (oldPools.length == newPools.length) = true
      all_goals
        simp only [len,↓reduceIte,bind_assoc,pure_bind,bind_pure] at endgame
        simpa only [len,↓reduceIte,bind,Except.bind,pure,Except.pure] using endgame
    have sc := scan_empty current reads cs (by
      intro text area mem i hi
      apply (blocked text area mem i hi).imp_right
      intro good
      obtain ⟨r,memR,ok⟩ := List.any_eq_true.mp good
      apply List.any_eq_true.mpr
      exact ⟨r,secondKept r (firstKept r (firstEq ▸ List.mem_append_left _ memR)),ok⟩)
    simp only [old,copied,sc,bind,Except.bind,pure,Except.pure]
    by_cases license : Licensed current [] reads <;> simp [DynamicRows.write,license,emit,pure,Except.pure,throw,throwThe,Except.toOption,Option.getD]
end CleanupProof.Live
