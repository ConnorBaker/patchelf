import ElfTheory.DynamicRows
import Editor.Dynamic
import Init.Data.BitVec.Lemmas

namespace DebugRowMeaning

theorem same_raw (before after delta : BitVec w) :
    before + delta = after + delta ↔ before = after := BitVec.add_left_inj delta

theorem transported (before after old new : BitVec w) :
    after + new = before + old ↔ new = before + old - after := by
  rw [BitVec.eq_sub_iff_add_eq, BitVec.add_comm after new]

theorem ordered_same_raw (source dest off stride raw : BitVec w) :
    dest + (off + stride) + raw = source + off + raw ↔ dest = source - stride := by
  rw [BitVec.add_left_inj, BitVec.add_comm off stride, ← BitVec.add_assoc,
    BitVec.add_left_inj, BitVec.eq_sub_iff_add_eq]

/-- In this original ELF the first byte of a backshifted DEBUG tag would fall
    inside the enrolled 32-byte ABI object. Both reads use the same mapped byte. -/
theorem stock_abi_conflict (dest : BitVec 32) (read : BitVec 32 → UInt8)
    (head : read dest = 21) (abi : read 0x400214 = 2) :
    dest + (120 + 8) + 0x1fd7c ≠ (0x40021c + 120) + 0x1fd7c := by
  intro target
  have atTag := (ordered_same_raw 0x40021c dest 120 8 0x1fd7c).mp target
  change dest = 0x400214 at atTag
  rw [atTag, abi] at head
  contradiction

example (base index stride delta : BitVec w) :
    (base - stride) + (index + stride) + delta = base + index + delta := by
  rw [BitVec.add_comm index stride, ← BitVec.add_assoc, BitVec.sub_add_cancel]

open Editor Header Dynamic ElfTheory

example (f : Format) (b : ByteArray) (rows : List WordRow) :
    DynamicRows.write f b rows = prefixBytes f rows (b.extract (rows.length*(2*f.width)) b.size) := by
  have same : (fun (acc : ByteArray) (r : WordRow) => acc ++ (f.encode r.1 f.width ++ f.encode r.2 f.width)) =
      (fun (acc : ByteArray) (tag,val) => acc ++ f.encode tag f.width ++ f.encode val f.width) := by
    funext acc r
    rcases r with ⟨t,v⟩
    simp [ByteArray.append_assoc]
  unfold DynamicRows.write prefixBytes
  change List.foldl (fun (acc : ByteArray) (r : WordRow) => acc ++ (f.encode r.1 f.width ++ f.encode r.2 f.width)) ByteArray.empty rows ++ _ = _
  rw [same]
end DebugRowMeaning
