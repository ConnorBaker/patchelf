import Init.Data.Nat.Div.Lemmas
import Lean.Elab.Tactic.Omega

/-! Arithmetic placement policy. No ELF or loader assumptions are implicit. -/
namespace CongruentPlacement

def nextCongruent (finish old alignment : Nat) : Nat :=
  finish + ((old % alignment + alignment - finish % alignment) % alignment)

theorem bounds (finish old : Nat) (positive : 0 < alignment) :
    finish ≤ nextCongruent finish old alignment ∧
      nextCongruent finish old alignment ≤ finish + alignment - 1 := by
  have := Nat.mod_lt (old % alignment + alignment - finish % alignment) positive
  unfold nextCongruent
  omega

theorem residue (finish old : Nat) (positive : 0 < alignment) :
    nextCongruent finish old alignment % alignment = old % alignment := by
  have small := Nat.mod_lt finish positive
  unfold nextCongruent
  calc
    (finish + (old % alignment + alignment - finish % alignment) % alignment) % alignment
        = (finish % alignment + (old % alignment + alignment - finish % alignment)) % alignment := by
          simp only [Nat.add_mod, Nat.mod_mod]
    _ = (old % alignment + alignment) % alignment := by congr 1; omega
    _ = old % alignment := by simp

theorem least (positive : 0 < alignment) (afterEnd : finish ≤ candidate)
    (sameResidue : candidate % alignment = old % alignment) :
    nextCongruent finish old alignment ≤ candidate := by
  have b := (bounds finish old positive).2
  have nmod := residue finish old positive
  by_cases contrary : nextCongruent finish old alignment ≤ candidate
  · exact contrary
  · have candidateBefore : candidate ≤ nextCongruent finish old alignment := by omega
    let delta := nextCongruent finish old alignment - candidate
    have deltaSmall : delta < alignment := by dsimp [delta]; omega
    have deltaMod : delta % alignment = delta := Nat.mod_eq_of_lt deltaSmall
    have sum : candidate + delta = nextCongruent finish old alignment := by dsimp [delta]; omega
    have sumMod := Nat.add_mod_eq_sub (a := candidate) (b := delta) (c := alignment)
    rw [sum, nmod, sameResidue, deltaMod] at sumMod
    have oldSmall := Nat.mod_lt old positive
    split at sumMod <;> omega

end CongruentPlacement
