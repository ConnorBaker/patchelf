import RowPair
open Patchelf Elf ClassView StoredNeeded
namespace StoredMeaning
abbrev E := Except String
abbrev planned := StoredSections.values
theorem zero_group_bytes (v : View) (ls : List LoadPages)
    (miss : v.runtimeOrigin (some ls) src a 0=.error err) (fit : a≤256^v.format.word) :
    v.runtimeBytes (some ls) (emit src ws) a 0=.ok ByteArray.empty := by
  simp only [View.runtimeBytes,origin_same,miss,Nat.add_zero,Nat.zero_le,decide_true,Bool.and_true,
    decide_eq_true fit]
  simp [need];rfl

end StoredMeaning
