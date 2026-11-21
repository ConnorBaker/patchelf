import Mathlib.Order.Interval.Set.Disjoint

/-- Occupied file bytes of two declared sections, including empty sections. -/
theorem section_support_disjoint (p n q m : Nat) :
    Disjoint (Set.Ico p (p + n)) (Set.Ico q (q + m)) ↔
      n = 0 ∨ m = 0 ∨ p + n ≤ q ∨ q + m ≤ p := by
  rw [Set.Ico_disjoint_Ico, min_le_iff, le_max_iff, le_max_iff]
  omega

/-- The ordered-endpoint test used by the historical splice proofs on positive spans. -/
theorem section_support_positive {p n q m : Nat} (hn : 0 < n) (hm : 0 < m) :
    Disjoint (Set.Ico p (p + n)) (Set.Ico q (q + m)) ↔
      p + n ≤ q ∨ q + m ≤ p := by
  rw [section_support_disjoint]
  omega
