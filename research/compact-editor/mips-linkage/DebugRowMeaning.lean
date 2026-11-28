import ElfTheory.DynamicRows
import Editor.Dynamic
import Init.Data.BitVec.Lemmas

namespace DebugRowMeaning

theorem same_raw (before after delta : BitVec w) :
    before + delta = after + delta ↔ before = after := BitVec.add_left_inj delta

theorem transported (before after old new : BitVec w) :
    after + new = before + old ↔ new = before + old - after := by
  rw [BitVec.eq_sub_iff_add_eq, BitVec.add_comm after new]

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
