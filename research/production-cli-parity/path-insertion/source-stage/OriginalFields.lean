import Patchelf.Elf.ClassPlacement

namespace Patchelf.Elf.ClassView
/-- Research abbreviation for the loops present in production 3b5f6f9.
    Its code is identical to the isolated four-group trial. -/
def Format.putFields (f : Format) (bs : ByteArray) (schema : Schema) (base : Nat)
    (fields : List (Slot × Nat)) : Except String ByteArray :=
  fields.foldlM (fun out (slot,value) => f.put out schema base slot value) bs
