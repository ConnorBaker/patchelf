import Std

namespace CountedGate437

/-- The two sides contain the exact counted-slice test in ClassView.requestedCString. -/
theorem extracts_own_bound (pool raw : ByteArray) (off : Nat) :
    (decide (off + raw.size < pool.size)).dand (fun _ =>
      pool.extract off (off + raw.size + 1) == raw.push 0) =
    (pool.extract off (off + raw.size + 1) == raw.push 0) := by
  rw [Bool.dand_eq_and]
  by_cases h : off + raw.size < pool.size
  · simp [h]
  · simp only [h, decide_false, Bool.false_and]
    apply Eq.symm
    apply Bool.eq_false_iff.mpr
    intro e
    have sz := congrArg ByteArray.size (beq_iff_eq.mp e)
    simp only [ByteArray.size_extract, ByteArray.size_push] at sz
    omega

#print axioms extracts_own_bound
end CountedGate437
