import Mathlib.Data.Fin.SuccPred
/- The arithmetic used for a retained section table index after deleting one row. -/
theorem retainedTableIndex {n : Nat} (cache : Fin (n + 1)) (survivor : Fin n) :
    (if (cache.succAbove survivor).val > cache.val then (cache.succAbove survivor).val - 1
     else (cache.succAbove survivor).val) = survivor.val := by
  by_cases h : survivor.castSucc < cache
  · rw [Fin.succAbove_of_castSucc_lt cache survivor h]
    simp [show ¬ cache.val < survivor.val from Nat.not_lt_of_ge (Nat.le_of_lt h)]
  · rw [Fin.succAbove_of_le_castSucc cache survivor (Nat.le_of_not_gt h)]
    have le : cache.val ≤ survivor.val := Nat.le_of_not_gt h
    simp [Fin.val_succ, show cache.val < survivor.val + 1 by omega]
