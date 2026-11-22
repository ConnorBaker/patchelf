import Mathlib.Data.Set.Disjoint
import Mathlib.Data.Set.Image

/-- Placing a payload at offset k preserves every demanded byte of a uniform
original exactly when its translated non-background support misses the demands.
The payload function takes the background value beyond its finite length. -/
theorem placement_eqOn_iff {α : Type*} (background : α) (payload : Nat → α)
    (demand : Set Nat) (k : Nat) :
    Set.EqOn (fun pos => if k ≤ pos then payload (pos - k) else background)
        (fun _ => background) demand ↔
      Disjoint demand ((fun i => k + i) '' {i | payload i ≠ background}) := by
  rw [Set.disjoint_left]
  constructor
  · rintro eq _ observed ⟨i, changed, rfl⟩
    exact changed (by simpa using eq observed)
  · intro apart pos observed
    by_cases inside : k ≤ pos
    · simp only [ite_eq_left inside]
      by_contra changed
      exact apart observed ⟨pos - k, changed, Nat.add_sub_of_le inside⟩
    · simp [inside]

#print axioms placement_eqOn_iff
