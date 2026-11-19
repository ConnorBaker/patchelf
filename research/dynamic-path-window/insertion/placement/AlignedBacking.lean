import CongruentPlacement

namespace ElfDenotation.AlignedBacking
/-- Align the new virtual root, subject to the independently available interior. -/
def amount (address size inside alignment : Nat) : Nat :=
  CongruentPlacement.nextCongruent (size-inside) address (max 8 alignment)

theorem placement (available : size-inside ≤ address) :
    size-inside ≤ amount address size inside alignment ∧
    amount address size inside alignment ≤ address ∧
    (address-amount address size inside alignment) % (max 8 alignment) = 0 ∧
    ∀ candidate, size-inside ≤ candidate → candidate ≤ address →
      (address-candidate) % (max 8 alignment) = 0 →
      amount address size inside alignment ≤ candidate := by
  let q := max 8 alignment
  have positive : 0 < q := by dsimp [q]; omega
  have lower := (CongruentPlacement.bounds (size-inside) address positive).1
  have upper := CongruentPlacement.least positive available (show address % q = address % q from rfl)
  have residue := CongruentPlacement.residue (size-inside) address positive
  change size-inside ≤ amount address size inside alignment at lower
  change amount address size inside alignment ≤ address at upper
  change amount address size inside alignment % q = address % q at residue
  have aligned : (address-amount address size inside alignment) % q = 0 := by
    have sum : amount address size inside alignment + (address-amount address size inside alignment) = address := by omega
    have arithmetic := Nat.add_mod_eq_sub (a := amount address size inside alignment)
      (b := address-amount address size inside alignment) (c := q)
    rw [sum,residue] at arithmetic
    have := Nat.mod_lt address positive
    have := Nat.mod_lt (address-amount address size inside alignment) positive
    split at arithmetic <;> omega
  refine ⟨lower,upper,aligned,?_⟩
  intro candidate enough bounded alignedCandidate
  have sum : candidate+(address-candidate) = address := by omega
  have candidateResidue : candidate % q = address % q := by
    have arithmetic := Nat.add_mod candidate (address-candidate) q
    rw [sum,alignedCandidate,Nat.add_zero,Nat.mod_mod] at arithmetic
    exact arithmetic.symm
  exact CongruentPlacement.least positive enough candidateResidue

theorem interior_bound :
    size-amount address size inside alignment ≤ inside := by
  have lower := (CongruentPlacement.bounds (size-inside) address
    (show 0 < max 8 alignment by omega)).1
  change size-inside ≤ amount address size inside alignment at lower
  omega
theorem zero_inside (bounded : size ≤ address)
    (aligned : (address-size) % max 8 alignment = 0) :
    amount address size 0 alignment = size := by
  have facts := placement (address := address) (size := size) (inside := 0)
    (alignment := alignment) (by simpa using bounded)
  have least := facts.2.2.2 size (by omega) bounded aligned
  have lower := facts.1
  omega
end ElfDenotation.AlignedBacking
