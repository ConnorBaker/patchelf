import Patchelf.CLI.PathOccurrences
open Patchelf.Elf ClassView
namespace PathElection

/-- Preserve a source row identity by filtering the already decorated array.
    Filtering first and then numbering counts only registered strings. -/
theorem sameRows (xs : Array α) (tag : α → Nat) (value : α → β) (both : Bool) :
    ShrinkPath.occurrences (xs.filter fun x => pathStringTag (tag x)) tag value both =
      ShrinkPath.occurrences xs tag value both := by
  have same (k : Nat) (e : k=15 ∨ k=29) :
      (xs.filter (fun x => pathStringTag (tag x))).findRev? (fun x => tag x == k) =
        xs.findRev? (fun x => tag x == k) := by
    simp only [Array.findRev?_eq_find?_reverse,← Array.filter_reverse, Array.find?_filter]
    congr 1
    funext x
    by_cases h : tag x = k
    · rcases e with rfl|rfl <;> simp [h,pathStringTag]
    · simp [h]
  unfold ShrinkPath.occurrences
  dsimp only
  rw [same 29 (.inr rfl),same 15 (.inl rfl)]
