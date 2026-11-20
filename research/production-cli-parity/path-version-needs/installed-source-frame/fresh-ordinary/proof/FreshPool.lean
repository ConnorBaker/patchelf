import Patchelf.Elf.Ops.ReplacePath
namespace Patchelf.Research.FreshPath
open Elf

theorem append_bytes (pool : StringTable) (text : ByteArray) :
    (pool.appendPathBytes text).bytes = pool.bytes ++ text.push 0 := by
  change (pool.bytes ++ text).push 0 = _
  rw [←ByteArray.append_toByteArray_singleton,ByteArray.append_assoc,ByteArray.append_toByteArray_singleton]

theorem append_counted (pool : StringTable) (text : ByteArray) :
    (pool.appendPathBytes text).bytes.extract pool.bytes.size (pool.bytes.size+text.size+1) = text.push 0 := by
  rw [append_bytes]
  apply ByteArray.extract_append_eq_right rfl
  simp [ByteArray.size_push,Nat.add_assoc]

theorem append_new (pool : StringTable) (text : ByteArray) (clean : StringTable.NoNullBytes text) :
    (pool.appendPathBytes text).toTable.lookup pool.bytes.size = some text := by
  let rec absent (i : Nat) : StringTable.findNullFrom text 0 i = none := by
    rw [StringTable.findNullFrom.eq_def]
    split
    · rename_i h
      rw [if_neg (show text[i] ≠ 0 from clean ⟨i,h⟩)]
      exact absent (i+1)
    · rfl
  termination_by text.size-i
  simpa only [absent 0,Option.getD_none] using
    StringTable.lookup_of_stored_bytes _ _ _ (append_counted pool text)

private theorem scan_append (b more : ByteArray) (start i : Nat)
    (ok : StringTable.findNullFrom b start i = some value) :
    StringTable.findNullFrom (b ++ more) start i = some value := by
  rw [StringTable.findNullFrom.eq_def] at ok
  split at ok
  · rename_i room
    rw [StringTable.findNullFrom.eq_def,dif_pos (by simp [ByteArray.size_append]; omega),
      ByteArray.getElem_append_left room]
    split at ok
    · rename_i zero
      have blank : more.extract (start-b.size) 0 = {} := ByteArray.extract_eq_empty_iff.mpr (by omega)
      simpa [zero,blank,ByteArray.extract_append,Nat.sub_eq_zero_of_le (Nat.le_of_lt room)] using ok
    · rename_i nz
      rw [if_neg nz]
      exact scan_append b more start (i+1) ok
  · contradiction
termination_by b.size-i

theorem append_old (pool : StringTable) (text : ByteArray) (seen : pool.lookup i = some value) :
    (pool.appendPathBytes text).toTable.lookup i = some value := by
  unfold StringTable.lookup at seen ⊢
  change (if (pool.appendPathBytes text).bytes.size ≤ i then none else StringTable.findNullFrom (pool.appendPathBytes text).bytes i i) = _
  rw [append_bytes]
  split at seen
  · contradiction
  · rename_i good
    rw [if_neg (by simp [ByteArray.size_append]; omega)]
    exact scan_append _ _ _ _ seen
end Patchelf.Research.FreshPath
#print axioms Patchelf.Research.FreshPath.append_new
#print axioms Patchelf.Research.FreshPath.append_old
