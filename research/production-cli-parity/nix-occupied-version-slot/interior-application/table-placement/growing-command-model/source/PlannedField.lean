import ProgramPayloads
import ReadWindow
import Fields
import FilledWindow
open Patchelf.Elf ClassView Encoder
namespace FixedOrigin.Payload

def plannedField (t : ElfFile) (f : Format) (schema : Schema) (base : Nat) (slot : Slot) : Nat :=
  let area := schema.locate slot base
  f.read (plannedWindow t area.pos (area.pos+area.len)) 0 area.len

theorem plannedField_eq (t : ElfFile) (f : Format) (schema : Schema) (base : Nat) (slot : Slot) :
    f.field (encodeBody t) schema base slot = plannedField t f schema base slot := by
  unfold Format.field plannedField
  have sliced := readExtract f (encodeBody t) (schema.locate slot base).pos
    (schema.locate slot base).len 0 (schema.locate slot base).len (by simp)
  simpa only [Nat.add_zero,plannedWindow_eq] using sliced

theorem filledField_eq (t : ElfFile) (src : ByteArray) (p n : Nat)
    (sourceBound : p+n ≤ src.size) (targetBound : p+n ≤ (encodeBody t).size)
    (f : Format) (schema : Schema) (base : Nat) (slot : Slot)
    (within : (schema.locate slot base).pos+(schema.locate slot base).len ≤ (encodeBody t).size)
    (clear : Separate p n (schema.locate slot base).pos (schema.locate slot base).len) :
    f.field (src.copySlice p (encodeBody t) p n) schema base slot = plannedField t f schema base slot := by
  unfold Format.field plannedField
  have sliced := readExtract f (src.copySlice p (encodeBody t) p n) (schema.locate slot base).pos
    (schema.locate slot base).len 0 (schema.locate slot base).len (by simp)
  simp only [Nat.add_zero] at sliced
  rw [sliced,fill_window sourceBound targetBound within clear,plannedWindow_eq]
end FixedOrigin.Payload
#print axioms FixedOrigin.Payload.filledField_eq
