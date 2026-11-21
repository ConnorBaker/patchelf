import Patchelf.Elf.ClassCacheNotes
open Patchelf.Elf.ClassView
namespace LinuxMainLoads
private theorem fold_active {keep : α → Bool} (project : α → β) (step : γ → β → γ)
    (neutral : ∀ x a, keep x = false → step a (project x) = a) (xs : List α) (a : γ) :
    ((xs.filter keep).map project).foldl step a = (xs.map project).foldl step a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    cases h : keep x <;> simp [h,ih,neutral x a]

/-- Removing empty file and memory records from the page-map actions preserves
    each original runtime byte, including its file origin and readability. -/
theorem byteObservation (rows : List (Slot → Nat)) (page addr : Nat) :
    initialByte (((rows.filter fun p => p .fileSize != 0 || p .memorySize != 0).map (loadPages page))) addr =
      initialByte (rows.map (loadPages page)) addr := by
  unfold initialByte
  apply fold_active
  intro p a empty
  have h : p .fileSize = 0 ∧ p .memorySize = 0 := by simpa using empty
  simp [loadPages,h.1,h.2,Span.overlaps]
#print axioms byteObservation
end LinuxMainLoads
