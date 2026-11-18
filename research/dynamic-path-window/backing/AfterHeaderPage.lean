import CongruentPlacement

namespace CongruentPlacement

/-- Least congruent sink past EOF and strictly beyond the PHT file-offset page.
Alignment and page granule are independent positive parameters. -/
def afterHeaderPage (fileEnd old alignment phoff page : Nat) : Nat :=
  nextCongruent (max fileEnd ((phoff / page + 1) * page)) old alignment

theorem afterHeaderPage_constraints (fileEnd old phoff : Nat)
    (alignPositive : 0 < alignment) (pagePositive : 0 < page) :
    fileEnd ≤ afterHeaderPage fileEnd old alignment phoff page ∧
    afterHeaderPage fileEnd old alignment phoff page % alignment = old % alignment ∧
    phoff / page < afterHeaderPage fileEnd old alignment phoff page / page := by
  have lower := (bounds (max fileEnd ((phoff / page + 1) * page)) old alignPositive).1
  have pageLower : (phoff / page + 1) * page ≤
      afterHeaderPage fileEnd old alignment phoff page := by
    unfold afterHeaderPage
    exact Nat.le_trans (Nat.le_max_right _ _) lower
  have quotient := (Nat.le_div_iff_mul_le pagePositive).mpr pageLower
  refine ⟨?_, residue _ old alignPositive, ?_⟩
  · exact Nat.le_trans (Nat.le_max_left _ _) lower
  · omega

theorem afterHeaderPage_least (alignPositive : 0 < alignment) (pagePositive : 0 < page)
    (afterEnd : fileEnd ≤ candidate) (sameResidue : candidate % alignment = old % alignment)
    (laterPage : phoff / page < candidate / page) :
    afterHeaderPage fileEnd old alignment phoff page ≤ candidate := by
  have quotient : phoff / page + 1 ≤ candidate / page := by omega
  have pageLower := (Nat.le_div_iff_mul_le pagePositive).mp quotient
  exact least alignPositive (Nat.max_le.mpr ⟨afterEnd, pageLower⟩) sameResidue

theorem afterHeaderPage_budget (fileEnd old phoff page : Nat)
    (alignPositive : 0 < alignment) :
    afterHeaderPage fileEnd old alignment phoff page ≤
      max fileEnd ((phoff / page + 1) * page) + alignment - 1 :=
  (bounds _ old alignPositive).2

example : afterHeaderPage 100 7 16 90 64 = 135 := by decide
example : afterHeaderPage 200 7 16 90 64 = 215 := by decide

end CongruentPlacement
