import Editor.StringPool
import Init.Data.Array.Find
import Batteries.Tactic.OpenPrivate

open private scan from Editor.StringPool
namespace Editor.StringPool

/-- The release at 2c2fb4768. Kept only for this universal comparison. -/
private def selectedLookup (pool : ByteArray) (i : Nat) : Except String ByteArray :=
  let suffix := pool.data.extract i pool.size
  match suffix.findIdx? (· == 0) with
  | some k => .ok ⟨suffix.extract 0 k⟩
  | none => .error "invalid string-table reference"

theorem native_lookup_eq_selected (pool : ByteArray) (i : Nat) :
    lookup pool i = selectedLookup pool i := by
  have asList (a : Array UInt8) (p : UInt8 → Bool) : a.findIdx? p = a.toList.findIdx? p := by
    cases a; exact List.findIdx?_toArray ..
  simp only [lookup,selectedLookup,scan,asList]
  have cut : (pool.data.extract i pool.size).toList = pool.data.toList.drop i := by
    rw [Array.toList_extract,List.extract_eq_take_drop,List.take_of_length_le (by simp)]
  rw [cut]
  cases h : (pool.data.toList.drop i).findIdx? (· == 0) with
  | none => rfl
  | some k =>
    have bound := (List.findIdx?_eq_some_iff_getElem.mp h).1
    simp only [List.length_drop,Array.length_toList,ByteArray.size_data] at bound
    simp
    apply ByteArray.ext
    simp only [ByteArray.data_extract]
    rw [Nat.min_eq_left (by omega : i + k ≤ pool.size)]

end Editor.StringPool
