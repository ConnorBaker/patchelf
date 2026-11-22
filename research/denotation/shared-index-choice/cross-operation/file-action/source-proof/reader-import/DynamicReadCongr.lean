module
public import Patchelf.Elf.Schemas

@[expose] public section
namespace Patchelf.Elf

/-- `decodeDynamicLoop` only inspects bytes via per-entry decodes; if
    two buffers/offsets agree on every per-entry decode in the
    iteration range, the loop produces equal outputs. -/
theorem decodeDynamicLoop_congr
    (bs1 bs2 : ByteArray) (baseOff1 baseOff2 maxCount : Nat)
    (hAgree : ∀ (j : Nat), j < maxCount →
      Decode.decodeDynEntry bs1 (baseOff1 + j * Layout.dynEntrySize)
      = Decode.decodeDynEntry bs2 (baseOff2 + j * Layout.dynEntrySize)) :
    ∀ (i : Nat) (acc : Array DynEntry),
      Decode.decodeDynamicLoop bs1 baseOff1 maxCount i acc
      = Decode.decodeDynamicLoop bs2 baseOff2 maxCount i acc := by
  apply Decode.decodeDynamicLoop.induct bs2 baseOff2 maxCount
  · intro i acc stop
    unfold Decode.decodeDynamicLoop
    simp only [dif_pos stop]
  · intro i acc more e last
    dsimp only [e] at last
    unfold Decode.decodeDynamicLoop
    simp only [dif_neg more, hAgree i (Nat.lt_of_not_ge more), last]
  · intro i acc more e acc₂ dec live ih
    dsimp only [e] at live
    unfold Decode.decodeDynamicLoop
    simp only [dif_neg more, hAgree i (Nat.lt_of_not_ge more)]
    exact ih

/-- `decodeDynamic` agrees on two buffers when per-entry decodes agree
    over the iteration range. -/
theorem decodeDynamic_congr
    (bs1 bs2 : ByteArray) (baseOff1 baseOff2 maxCount : Nat)
    (hAgree : ∀ (j : Nat), j < maxCount →
      Decode.decodeDynEntry bs1 (baseOff1 + j * Layout.dynEntrySize)
      = Decode.decodeDynEntry bs2 (baseOff2 + j * Layout.dynEntrySize)) :
    Decode.decodeDynamic bs1 baseOff1 maxCount
    = Decode.decodeDynamic bs2 baseOff2 maxCount := by
  unfold Decode.decodeDynamic
  exact decodeDynamicLoop_congr bs1 bs2 baseOff1 baseOff2 maxCount hAgree 0 #[]

end Patchelf.Elf
