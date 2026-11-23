import Tree
import Init.Data.Range.Lemmas
open Editor
namespace Tree
theorem littleTwo (a : ByteArray) (room : ¬16+2 > a.size) : Header.word a 16 2 false =
    .ok ((0 * 256 + a[17]!.toNat) * 256 + a[16]!.toNat) := by
  simp only [Header.word, if_neg room, Bool.false_eq_true, ↓reduceIte, Std.Legacy.Range.forIn_eq_forIn_range']
  rfl
theorem checked : Header.word original 16 2 false = .ok 2 := by
  rw [littleTwo original (by rw [size]; decide),b_16,b_17]
  rfl
#print axioms checked
end Tree
