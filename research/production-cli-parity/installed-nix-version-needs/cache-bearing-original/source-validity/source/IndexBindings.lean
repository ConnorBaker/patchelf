import Patchelf.Elf.PathSymbolNames
open Patchelf.Elf ClassView
namespace CacheRoles

def moveIndex (removed index : Nat) := if index < removed then index else index-1

/-- Source references follow the removed occurrence, including duplicate rows. -/
theorem erased_reference (xs : Array α) (removed index : Nat)
    (drop : removed < xs.size) (other : index ≠ removed) :
    (xs.eraseIdx removed drop)[moveIndex removed index]? = xs[index]? := by
  by_cases before : index < removed
  · simpa only [moveIndex,if_pos before] using
      (Array.getElem?_eraseIdx_of_lt (xs := xs) drop before)
  · have ge : removed ≤ index-1 := by omega
    simpa only [moveIndex,if_neg before,Nat.sub_add_cancel (by omega : 1 ≤ index)] using
      (Array.getElem?_eraseIdx_of_ge (xs := xs) drop ge)

def originalIndex (removed compact : Nat) := if compact < removed then compact else compact+1

theorem original_ne (removed compact : Nat) : originalIndex removed compact ≠ removed := by
  unfold originalIndex
  split <;> omega

theorem move_original (removed compact : Nat) : moveIndex removed (originalIndex removed compact) = compact := by
  by_cases before : compact < removed
  · simp [moveIndex,originalIndex,before]
  · have after : ¬compact+1 < removed := by omega
    simp [moveIndex,originalIndex,before,after]

theorem original_move (other : index ≠ removed) : originalIndex removed (moveIndex removed index) = index := by
  by_cases before : index < removed
  · simp [moveIndex,originalIndex,before]
  · have after : ¬index-1 < removed := by omega
    have positive : 1 ≤ index := by omega
    simp [moveIndex,originalIndex,before,after,Nat.sub_add_cancel positive]

theorem original_injective (removed : Nat) : Function.Injective (originalIndex removed) := by
  intro a b eq
  have same := congrArg (moveIndex removed) eq
  simpa only [move_original] using same

theorem original_zero (positive : 0 < removed) : originalIndex removed 0 = 0 := by
  simp only [originalIndex,positive,if_true]

theorem original_bound (drop : removed < size) (live : compact < size-1) :
    originalIndex removed compact < size := by
  unfold originalIndex
  split <;> omega

theorem compact_reference (xs : Array α) (removed compact : Nat) (drop : removed < xs.size) :
    (xs.eraseIdx removed drop)[compact]? = xs[originalIndex removed compact]? := by
  rw [Array.getElem?_eraseIdx drop]
  unfold originalIndex
  split <;> rfl

end CacheRoles
#print axioms CacheRoles.erased_reference
