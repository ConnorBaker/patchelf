import Init.Data.Range.Lemmas
namespace Direct
theorem through {α ε : Type} (n count : Nat) (room : n < count)
    (states : Nat → α) (out : Except ε α) (step : Nat → α → Except ε (ForInStep α))
    (next : ∀ i < n, step i (states i) = .ok (.yield (states (i+1))))
    (last : step n (states n) = out.map ForInStep.done) :
    forIn [:count] (states 0) step = out := by
  have scan (k i : Nat) (sum : i+k = count) (le : i ≤ n) :
      forIn (List.range' i k) (states i) step = out := by
    induction k generalizing i with
    | zero => omega
    | succ k ih =>
      rw [List.range'_succ,List.forIn_cons]
      by_cases stop : i = n
      · subst i; rw [last]; cases out <;> rfl
      · rw [next i (by omega)]
        exact ih (i+1) (by omega) (by omega)
  simpa [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size] using
    scan count 0 (by omega) (by omega)

end Direct
