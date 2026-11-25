import Init.Omega
import Init.Data.ByteArray.Lemmas

namespace CallbackCapacity

/-- Version records, string pool, new name and its NUL, and an aligned callback word. -/
def reserved (definitions strings nameBytes : Nat) :=
  (definitions + (strings + (nameBytes + 1)) + 15) / 8 * 8

theorem fits (definitions strings nameBytes capacity : Nat) :
    reserved definitions strings nameBytes ≤ capacity ↔
      definitions + strings + nameBytes + 1 + 8 ≤ capacity / 8 * 8 := by
  unfold reserved
  omega

theorem sourceBuffers (definitions strings path : ByteArray) (capacity : Nat) :
    (definitions.size + (strings ++ path.push 0).size + 15) / 8 * 8 ≤ capacity ↔
      definitions.size + strings.size + path.size + 1 + 8 ≤ capacity / 8 * 8 := by
  simpa [reserved, Nat.add_assoc] using fits definitions.size strings.size path.size capacity

theorem originalLLD (name : ByteArray) :
    reserved 56 189 name.size ≤ 0x930 ↔ name.size ≤ 2098 := by
  rw [fits]
  omega

end CallbackCapacity
