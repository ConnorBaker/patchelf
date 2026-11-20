import Init.Data.List.Nat.Erase
import Std.Tactic

/-- An independently selected surviving occurrence retains its value after one
    indexed deletion, including when equal-valued occurrences are adjacent. -/
theorem lookup_survivor (xs : List α) (note i : Nat) (different : i ≠ note) :
    (xs.eraseIdx note)[if i > note then i - 1 else i]? = xs[i]? := by
  by_cases h : note < i
  · rw [if_pos h, List.getElem?_eraseIdx_of_ge (show note ≤ i - 1 by omega)]
    congr 1
    omega
  · rw [if_neg h, List.getElem?_eraseIdx_of_lt (show i < note by omega)]
#print axioms lookup_survivor
