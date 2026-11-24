import Editor.Dynamic
import Init.Data.Range.Lemmas
open Editor Header Dynamic
namespace Editor.Dynamic
private def byte (x i : Nat) := (x >>> (i*8)).toUInt8.toNat
theorem encode_size (f : Format) (x w : Nat) : (f.encode x w).size = w := by
  simp [Format.encode,le]; split <;> simp [ByteArray.size]
private theorem atE (f : Format) (x w i : Nat) (h : i<w) :
    ((f.encode x w)[i]'(by simpa [encode_size] using h)).toNat =
      byte x (if f.big then w-1-i else i) := by
  rcases f with ⟨wide,big⟩; cases big <;>
    simp [byte,Format.encode,le,ByteArray.getElem_eq_getElem_data,Array.getElem_reverse]
private theorem pairE (f : Format) (a b w i : Nat) (h : i<2*w) :
    ((f.encode a w ++ f.encode b w)[i]!).toNat =
    if i<w then byte a (if f.big then w-1-i else i) else byte b (if f.big then w-1-(i-w) else i-w) := by
  rw [getElem!_pos _ _ (by simp [encode_size];omega)]
  by_cases hi : i<w
  · rw [ite_eq_left hi,ByteArray.getElem_append_left (by simpa [encode_size] using hi),atE _ _ _ _ hi]
  · rw [ite_eq_right hi,ByteArray.getElem_append_right (by simp [encode_size];omega),atE _ _ _ _ (by simp [encode_size];omega),encode_size]

/-- The ordinary dynamic-cell reader decodes both ordinary encodings, modulo the file width. -/
theorem wire_pair (f : Format) (a b : Nat) :
    cellAt f (f.encode a f.width ++ f.encode b f.width) 0 =
      .ok (a%256^f.width,b%256^f.width) := by
  have size : (f.encode a f.width ++ f.encode b f.width).size = 2*f.width := by simp [encode_size]; omega
  simp only [cellAt,Nat.zero_mul,Nat.zero_add,Nat.one_mul,←size,ByteArray.extract_zero_size]
  rcases f with ⟨wide,big⟩; cases wide <;> cases big <;>
    simp [Format.width,Format.pick,Format.read,word,encode_size,Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals simp (disch := decide) [List.range'_succ, List.foldl, pairE,byte,pure,Except.pure,
    Nat.shiftRight_eq_div_pow, Nat.toUInt8, UInt8.toNat_ofNat'] <;> omega

end Editor.Dynamic
