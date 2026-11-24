import CongruentPlacement
open CongruentPlacement
theorem alignedDestination (joint cursor align : Nat) (h : joint % align = 0) :
    nextCongruent joint cursor align = joint + cursor % align := by
  simp [nextCongruent, h]
theorem leastAfterPage {joint cursor align candidate : Nat} (h : joint % align = 0)
    (pos : 0 < align) (after : joint ≤ candidate) (same : candidate % align = cursor % align) :
    joint + cursor % align ≤ candidate := by
  rw [← alignedDestination joint cursor align h]
  exact least pos after same
