import Init.Data.UInt.Bitwise
namespace NixSlot

def choose (old mask : UInt8) := old ^^^ ~~~mask

theorem fits (old mask : UInt8) :
    choose old mask &&& mask = old &&& mask ∧ (choose old mask ≠ old ↔ mask ≠ 255) := by
  constructor
  · simp only [choose, ← UInt8.toBitVec_inj, UInt8.toBitVec_and, UInt8.toBitVec_xor,
      UInt8.toBitVec_not, BitVec.eq_of_getElem_eq_iff, BitVec.getElem_and, BitVec.getElem_xor,
      BitVec.getElem_not]
    intro i hi
    cases old.toBitVec[i] <;> cases mask.toBitVec[i] <;> rfl
  · apply not_congr
    simp only [choose, ← UInt8.toBitVec_inj, UInt8.toBitVec_xor, UInt8.toBitVec_not]
    calc
      (old.toBitVec ^^^ ~~~mask.toBitVec = old.toBitVec) ↔ ~~~mask.toBitVec = 0 := by
        simpa using BitVec.xor_right_inj (x := ~~~mask.toBitVec) (y := 0) old.toBitVec
      _ ↔ mask.toBitVec = (255 : UInt8).toBitVec := by
        simpa only [BitVec.not_zero, BitVec.not_not] using
          (@BitVec.not_inj 8 (~~~mask.toBitVec) 0).symm


theorem feasible (old mask : UInt8) :
    (∃ b, b &&& mask = old &&& mask ∧ b ≠ old) ↔ mask ≠ 255 := by
  constructor
  · rintro ⟨b, same, diff⟩ rfl
    apply diff
    simpa only [← UInt8.toBitVec_inj, UInt8.toBitVec_and,
      show (255:UInt8).toBitVec = BitVec.allOnes 8 by rfl, BitVec.and_allOnes] using same
  · intro h
    exact ⟨choose old mask, (fits old mask).1, (fits old mask).2.mpr h⟩

end NixSlot
#print axioms NixSlot.feasible
