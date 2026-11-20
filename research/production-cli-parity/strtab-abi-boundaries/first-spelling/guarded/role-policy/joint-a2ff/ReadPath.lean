import RawPool
import FirstPathLaw
namespace Patchelf.Elf

/-- The original pathless pool and a raw NUL-free spelling imply a
    successful read by the original string-table interpreter at the installed
    offset. This also covers paths that cannot be decoded as UTF-8. -/
theorem firstPathReads (input : ByteArray) (t : ElfFile) (e : ValidElfFile)
    (mode : Bool) (path : ByteArray) (d : e.dynamic.isSome)
    (defs : Option (ClassView.SourceDefinitions input)) (z : e.dynstr.size = 0)
    (safe : StringTable.NoNullBytes path) :
    (replacePathBytes input t e mode path d defs).dynstr.toTable.lookup 1 = some path := by
  change (StringTable.mk (replacePathBytes input t e mode path d defs).dynstr.bytes).lookup 1 = _
  rw [replacePathBytes_firstPool input t e mode path d defs z]
  have push (a b : ByteArray) (c : UInt8) : (a ++ b).push c = a ++ b.push c := by
    apply ByteArray.ext
    simp only [ByteArray.data_push, ByteArray.data_append, Array.push_eq_append, Array.append_assoc]
  rw [push]
  exact Patchelf.Research.ProductionInsertion.raw_appended_path ⟨#[0]⟩ path safe

end Patchelf.Elf
#print axioms Patchelf.Elf.firstPathReads
