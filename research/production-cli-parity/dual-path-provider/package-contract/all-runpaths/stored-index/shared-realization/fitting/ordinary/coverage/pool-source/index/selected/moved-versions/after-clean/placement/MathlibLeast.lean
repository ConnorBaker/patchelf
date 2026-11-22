import Mathlib.Data.Nat.Find
theorem witnessFromMathlib {P : Nat → Prop} {n : Nat} (yes : P n) :
    ∃ k ≤ n, P k ∧ ∀ i < k, ¬P i := by
  classical
  let nonempty : ∃ k, P k := ⟨n,yes⟩
  exact ⟨Nat.find nonempty,Nat.find_min' nonempty yes,Nat.find_spec nonempty,fun _ h => Nat.find_min nonempty h⟩
#print axioms witnessFromMathlib
