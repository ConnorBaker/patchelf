import Editor.Dynamic
import Init.Data.Range.Lemmas
open Editor Header Dynamic
namespace Editor.Dynamic
private def byte (x i : Nat) := (x >>> (i*8)).toUInt8.toNat
private theorem sizeE (f : Format) (x w : Nat) : (f.encode x w).size = w := by
  simp [Format.encode,le]; split <;> simp [ByteArray.size]
private theorem atE (f : Format) (x w i : Nat) (h : i<w) :
    ((f.encode x w)[i]'(by simpa [sizeE] using h)).toNat =
      byte x (if f.big then w-1-i else i) := by
  rcases f with ⟨wide,big⟩; cases big <;>
    simp [byte,Format.encode,le,ByteArray.getElem_eq_getElem_data,Array.getElem_reverse]
private theorem pairE (f : Format) (a b w i : Nat) (h : i<2*w) :
    ((f.encode a w ++ f.encode b w)[i]!).toNat =
    if i<w then byte a (if f.big then w-1-i else i) else byte b (if f.big then w-1-(i-w) else i-w) := by
  rw [getElem!_pos _ _ (by simp [sizeE];omega)]
  by_cases hi : i<w
  · rw [if_pos hi,ByteArray.getElem_append_left (by simpa [sizeE] using hi),atE _ _ _ _ hi]
  · rw [if_neg hi,ByteArray.getElem_append_right (by simp [sizeE];omega),atE _ _ _ _ (by simp [sizeE];omega),sizeE]

/-- The ordinary dynamic-cell reader decodes both ordinary encodings, modulo the file width. -/
theorem wire_pair (f : Format) (a b : Nat) :
    cellAt f (f.encode a f.width ++ f.encode b f.width) 0 =
      .ok (a%256^f.width,b%256^f.width) := by
  have size : (f.encode a f.width ++ f.encode b f.width).size = 2*f.width := by simp [sizeE]; omega
  simp only [cellAt,Nat.zero_mul,Nat.zero_add,Nat.one_mul,←size,ByteArray.extract_zero_size]
  rcases f with ⟨wide,big⟩; cases wide <;> cases big <;>
    simp [Format.width,Format.pick,Format.read,word,sizeE,Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals simp (disch := decide) [List.range'_succ, List.foldl, pairE,byte,pure,Except.pure,
    Nat.shiftRight_eq_div_pow, Nat.toUInt8, UInt8.toNat_ofNat'] <;> omega

/-- The source flags and the canonical tag suffice; the input bound survives ORing this bit. -/
theorem flags_wire (f : Format) (v : Nat) (fits : v < 256^f.width) :
    cellAt f (f.encode flags1 f.width ++ f.encode (v ||| nodeflib) f.width) 0 =
      .ok (flags1,v ||| nodeflib) := by
  have flag : flags1 < 256^f.width := by rcases f with ⟨wide,big⟩; cases wide <;> cases big <;> decide
  have bit : nodeflib < 256^f.width := by rcases f with ⟨wide,big⟩; cases wide <;> cases big <;> decide
  have pow : 256^f.width = 2^(8*f.width) := by rw [Nat.pow_mul]
  rw [wire_pair, Nat.mod_eq_of_lt flag, Nat.mod_eq_of_lt]
  rw [pow] at fits bit ⊢
  exact Nat.or_lt_two_pow fits bit

end Editor.Dynamic
