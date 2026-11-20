import Patchelf.Elf.ClassView
import Patchelf.Elf.Basic
import Init.Data.List.Sublist
import Init.Data.Array.Lemmas
import Init.Data.ByteArray.Lemmas

open Patchelf.Elf Patchelf.Elf.ClassView

namespace LiveNameInfix

/-- Existing core list relation; no independent byte-string semantics. -/
theorem extract_infix (bytes : ByteArray) (lo hi : Nat) :
    (bytes.extract lo hi).data.toList <:+: bytes.data.toList := by
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

/-- Successful production C-string lookup returns an actual source slice. -/
theorem found_slice (bytes : ByteArray) (lo i : Nat) (name : ByteArray)
    (hit : StringTable.findNullFrom bytes lo i = some name) :
    ∃ stop, name = bytes.extract lo stop := by
  induction i using StringTable.findNullFrom.induct bytes with
  | case1 i inside zero =>
    rw [StringTable.findNullFrom] at hit
    simp only [ dif_pos inside, if_pos zero, Option.some.injEq] at hit
    exact ⟨i, hit.symm⟩
  | case2 i inside nonzero ih =>
    rw [StringTable.findNullFrom] at hit
    simp only [ dif_pos inside, if_neg nonzero] at hit
    exact ih hit
  | case3 i outside =>
    rw [StringTable.findNullFrom] at hit
    simp only [ dif_neg outside] at hit
    contradiction

theorem lookup_infix (pool : StringTable) (index : Nat) (name : ByteArray)
    (hit : pool.lookup index = some name) : name.data.toList <:+: pool.bytes.data.toList := by
  unfold StringTable.lookup at hit
  split at hit
  · contradiction
  · obtain ⟨stop, rfl⟩ := found_slice pool.bytes index index name hit
    exact extract_infix _ _ _

/-- A retained lookup in an actually file-backed pool forces each contiguous
    byte sequence in that name to remain in the file. ASCII/32-byte Nix hashes
    are an immediate specialization; the implication itself needs neither. -/
theorem file_contains (file : ByteArray) (backing : Span) (index : Nat)
    (name hash : ByteArray)
    (hit : (StringTable.mk (backing.bytes file)).lookup index = some name)
    (registered : hash.data.toList <:+: name.data.toList) :
    hash.data.toList <:+: file.data.toList :=
  registered.trans ((lookup_infix _ _ _ hit).trans (extract_infix _ _ _))

/-- Apply independently to each file's own elected pool; equality of a retained
    decoded name gives file occurrence even when the pool moves. -/
theorem retained_contains (src dst : ByteArray) (before after : Span)
    (i j : Nat) (name hash : ByteArray)
    (old : (StringTable.mk (before.bytes src)).lookup i = some name)
    (new : (StringTable.mk (after.bytes dst)).lookup j = some name)
    (registered : hash.data.toList <:+: name.data.toList) :
    hash.data.toList <:+: src.data.toList ∧ hash.data.toList <:+: dst.data.toList :=
  ⟨file_contains src before i name hash old registered,
   file_contains dst after j name hash new registered⟩

end LiveNameInfix
