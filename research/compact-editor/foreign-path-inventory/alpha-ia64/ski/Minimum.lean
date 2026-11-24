import Editor.Header

open Editor.Header

private theorem fold_grows (f : Nat → α → Nat) (step : ∀ n a, n ≤ f n a) (xs : List α) (n : Nat) :
    n ≤ xs.foldl f n := by
  induction xs generalizing n with
  | nil => exact Nat.le_refl _
  | cons a xs ih => exact Nat.le_trans (step n a) (ih _)

theorem firstFree_ge (rs : List Area) (n k len : Nat) : n ≤ firstFree rs n k len := by
  have pos : 0 < max 1 k := by omega
  have up (m : Nat) : m ≤ (m + max 1 k - 1) / max 1 k * max 1 k := by
    have := Nat.lt_div_mul_add (a := m + max 1 k - 1) pos
    omega
  refine Nat.le_trans (up n) (fold_grows _ ?_ _ _)
  intro i a
  split
  next h =>
    simp [Area.overlaps] at h
    exact Nat.le_trans (by omega : i ≤ a.stop) (up _)
  next => exact Nat.le_refl _

/-- The actual two coordinate expressions in freshPlace. The original first LOAD
    remains in the table, so no newly inserted LOAD can become a lower unwind base. -/
theorem segment_ge (first : Entry) (rest : List Entry) (occupied : List Area)
    (together : Bool) (off k n : Nat) :
    first.va ≤ (if together then first.va+off else firstFree occupied
      ((first::rest).foldl (fun m p => max m (p.va+p.extent)) 0) k n) := by
  split
  · omega
  · apply Nat.le_trans _ (firstFree_ge ..)
    apply Nat.le_trans _ (fold_grows _ (fun m p => Nat.le_max_left m (p.va+p.extent)) rest _)
    simp
