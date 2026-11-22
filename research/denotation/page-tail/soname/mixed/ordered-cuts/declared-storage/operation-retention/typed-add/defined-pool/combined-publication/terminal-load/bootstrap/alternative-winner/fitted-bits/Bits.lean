import Init.Data.UInt.Bitwise

namespace FittedBits

/-- Combine the original bits that a reader demands with the fitted byte's other bits. -/
def choose (original fitted mask : UInt8) : UInt8 :=
  (original &&& mask) ||| (fitted &&& ~~~mask)

theorem solution (original fitted mask x : UInt8) :
    x = choose original fitted mask ↔
    x &&& mask = original &&& mask ∧ x &&& ~~~mask = fitted &&& ~~~mask := by
  simp only [choose, ← UInt8.toBitVec_inj, UInt8.toBitVec_and, UInt8.toBitVec_or,
    UInt8.toBitVec_not, BitVec.eq_of_getElem_eq_iff, BitVec.getElem_and,
    BitVec.getElem_or, BitVec.getElem_not]
  constructor
  · intro h
    constructor <;> intro i hi <;> rw [h i hi] <;> cases mask.toBitVec[i] <;> simp
  · rintro ⟨inc,exc⟩ i hi
    have a := inc i hi
    have b := exc i hi
    cases hm : mask.toBitVec[i]
    · simpa [hm] using b
    · simpa [hm] using a

end FittedBits
