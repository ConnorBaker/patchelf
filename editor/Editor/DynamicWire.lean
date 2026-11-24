import Editor.Dynamic
import Init.Data.Range.Lemmas
open Editor Header Dynamic
namespace Editor.Dynamic
theorem encode_size (f : Format) (x w : Nat) : (f.encode x w).size = w := by
  simp [Format.encode,le]; split <;> simp [ByteArray.size]

/-- The ordinary dynamic-cell reader decodes both ordinary encodings, modulo the file width. -/
theorem wire_pair (f : Format) (a b : Nat) :
    cellAt f (f.encode a f.width ++ f.encode b f.width) 0 =
      .ok (a%256^f.width,b%256^f.width) := by
  have size : (f.encode a f.width ++ f.encode b f.width).size = 2*f.width := by simp [encode_size]; omega
  simp only [cellAt,Nat.zero_mul,Nat.zero_add,Nat.one_mul,←size,ByteArray.extract_zero_size]
  rcases f with ⟨wide,big⟩; cases wide <;> cases big <;>
    simp [Format.width,Format.pick,Format.read,word,encode_size,Std.Legacy.Range.forIn_eq_forIn_range']
  all_goals simp (disch := decide) [List.range'_succ,List.foldl,pure,Except.pure]
  all_goals simp (disch := simp only [ByteArray.size_append,encode_size,Format.width,Format.pick]; decide) only
    [getElem!_pos,ByteArray.getElem_eq_getElem_data]
  all_goals simp [Format.encode,le,Array.getElem_reverse,
    Nat.shiftRight_eq_div_pow,Nat.toUInt8,UInt8.toNat_ofNat'] <;> omega

end Editor.Dynamic
