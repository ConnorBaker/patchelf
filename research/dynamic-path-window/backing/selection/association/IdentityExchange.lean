import ExchangeSections
namespace ElfDenotation.NoteSwapRemoval
open Growth
theorem exchange_same (source : Buffer) (a : Nat) : exchange source a a = source := by
  cases source with
  | mk n bytes =>
    unfold exchange
    congr 1
    funext i
    have read := exchange_byte_frame (source := (⟨n,bytes⟩ : Buffer)) (a := a) (b := a)
      (i := i.val) (Or.inl rfl)
    simpa only [exchange,Buffer.byte,i.isLt,↓reduceDIte] using read
end ElfDenotation.NoteSwapRemoval
