import Std.Tactic

namespace EmptySupport
/-- The min/max form of Mathlib's Set.Ico_disjoint_Ico. -/
def Disjoint (a b c d : Nat) : Prop := min b d ≤ max a c

theorem support_iff (a b c d : Nat) :
    Disjoint a b c d ↔ ∀ x, ¬ (a ≤ x ∧ x < b ∧ c ≤ x ∧ x < d) := by
  unfold Disjoint
  constructor
  · intro h x hx; omega
  · intro h
    have atMax := h (max a c)
    omega

theorem positive_iff (a b c d : Nat) (ha : a < b) (hc : c < d) :
    Disjoint a b c d ↔ b ≤ c ∨ d ≤ a := by
  unfold Disjoint
  omega

theorem sizes_iff (a n c m : Nat) :
    Disjoint a (a+n) c (c+m) ↔ n = 0 ∨ m = 0 ∨ a+n ≤ c ∨ c+m ≤ a := by
  unfold Disjoint
  omega

theorem empty (a c d : Nat) : Disjoint a a c d := by
  unfold Disjoint
  omega

theorem outside (a b c d x : Nat) (h : Disjoint a b c d)
    (hx : a ≤ x ∧ x < b) : x < c ∨ d ≤ x := by
  have := (support_iff a b c d).mp h x
  omega

example : Disjoint 0 10 5 5 := by unfold Disjoint; omega
example : ¬ (10 ≤ 5 ∨ 5 ≤ (0 : Nat)) := by omega
example : ¬ Disjoint 0 10 5 6 := by unfold Disjoint; omega
#print axioms support_iff
#print axioms positive_iff
#print axioms sizes_iff
end EmptySupport
