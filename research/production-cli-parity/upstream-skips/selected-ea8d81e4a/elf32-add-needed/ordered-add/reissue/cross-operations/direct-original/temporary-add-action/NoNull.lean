module
public import Patchelf.Elf.Basic
import all Patchelf.Elf.Basic
@[expose] public section
namespace TemporaryDependency
/-- Reuse the existing scanner theorem rather than re-proving byte traversal. -/
theorem counted_of_noNull (name : ByteArray)
    (safe : Patchelf.Elf.StringTable.NoNullBytes name) :
    (Patchelf.Elf.StringTable.findNullFrom name 0 0).getD name = name := by
  rw [Patchelf.Elf.StringTable.findNullFrom_none_of_noNullBytes name safe]; rfl
end TemporaryDependency
