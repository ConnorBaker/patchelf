import TagName
open Patchelf.Elf Reader Writer
namespace RetagName.Cases
private def prior := ".dynstr".toUTF8.push 0 ++ ".dynamic".toUTF8.push 0 ++ ".dyn".toUTF8 ++ writeU64 29
private def fresh := Encoder.splice prior 21 (writeU64 15)
private def result (bs : ByteArray) (offset : Nat) := (Decode.decodeStringTable bs 0 29).lookup offset
#guard readU64 prior 21 == 29
#guard result prior 0 == some ".dynstr".toUTF8 && result fresh 0 == some ".dynstr".toUTF8
#guard result prior 8 == some ".dynamic".toUTF8 && result fresh 8 == some ".dynamic".toUTF8
#guard result prior 17 == some (".dyn".toUTF8.push 29) && result fresh 17 == some (".dyn".toUTF8.push 15)
#guard result prior 17 != some ".dynstr".toUTF8 && result fresh 17 != some ".dynstr".toUTF8
#guard result prior 17 != some ".dynamic".toUTF8 && result fresh 17 != some ".dynamic".toUTF8
#guard result prior 21 == some ⟨#[29]⟩ && result fresh 21 != some ⟨#[29]⟩
#guard result prior 21 != some ⟨#[15]⟩ && result fresh 21 == some ⟨#[15]⟩
example (pos start length index : Nat) (src : ByteArray) (fit : pos+8 ≤ src.size)
    (old : readU64 src pos = 29) :
    (Decode.decodeStringTable src start length).lookup index = some ".dynstr".toUTF8 ↔
    (Decode.decodeStringTable (Encoder.splice src pos (writeU64 15)) start length).lookup index =
      some ".dynstr".toUTF8 := retag_lookup _ _ _ _ _ _ fit old (by rw [←Array.mem_toList_iff]; decide) (by rw [←Array.mem_toList_iff]; decide)
end RetagName.Cases
#print axioms RetagName.retag_lookup
#print axioms RetagName.selector
