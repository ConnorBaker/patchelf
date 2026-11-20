import Patchelf.Elf.MappedPathSet
open Patchelf.Elf ClassView StoredNeeded MappedPathSet
namespace CleanupProof
set_option maxRecDepth 2048
set_option maxHeartbeats 600000
theorem loop_same (xs : List α) (init : β) (f : α → β → Except String (ForInStep β))
    (same : ∀ x ∈ xs, f x init = .ok (.yield init)) : forIn xs init f = .ok init := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, same x (by simp)]
    exact ih (fun y hy => same y (by simp [hy]))

def scan (current : ByteArray) (reads : List Span) (occurrences : List (ByteArray × Span)) : Except String Words := do
  let mut words := []
  for (old,area) in occurrences do
    let mut start := none
    for i in [:old.size+1] do
      let pos := area.pos+i
      let clear := i < old.size && pos < current.size && current[pos]? == old[i]? &&
        !reads.any (fun r => r.pos ≤ pos && pos < r.pos+r.len)
      if clear then start := some (start.getD pos)
      else if let some lo := start then
        let span := Span.mk lo (pos-lo)
        let bytes := rewritePathRange (span.bytes current) 0 span.len
          (ByteArray.mk (Array.replicate (span.len+1) 0))
        words := (span,bytes)::words
        start := none
  return words

theorem scan_empty (current : ByteArray) (reads : List Span) (occurrences : List (ByteArray × Span))
    (blocked : ∀ old area, (old,area) ∈ occurrences → ∀ i, i < old.size →
      (current[area.pos+i]? == old[i]?) = false ∨
      (reads.any (fun r => r.pos ≤ area.pos+i && area.pos+i < r.pos+r.len)) = true) :
    scan current reads occurrences = .ok [] := by
  unfold scan
  simp only [pure_bind]
  rw [show (forIn occurrences ([] : Words) _) = .ok [] from loop_same _ _ _ (by
    rintro ⟨old,area⟩ member
    have clear (i : Nat) : (decide (i < old.size) && decide (area.pos+i < current.size) &&
        (current[area.pos+i]? == old[i]?) &&
        !reads.any (fun r => r.pos ≤ area.pos+i && area.pos+i < r.pos+r.len)) = false := by
      by_cases h : i < old.size
      · rcases blocked old area member i h with off | kept
        · simp [off]
        · simp [kept]
      · simp [h]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range']
    simp only [clear, Bool.false_eq_true, ↓reduceIte]
    rw [loop_same _ _ _ (by intro i hi; rfl)]
    rfl)]
  rfl
end CleanupProof
