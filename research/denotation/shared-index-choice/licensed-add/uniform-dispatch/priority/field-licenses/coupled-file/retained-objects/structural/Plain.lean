module
public import Patchelf.Elf.MappedPathSet
import all Patchelf.Elf.Basic
@[expose] public section
open Patchelf.Elf
namespace CoupledSupport
theorem visible_of_plain (text : ByteArray) (plain : text.data.contains 0 = false) :
    InterpSection.visible text = text := by
  have clean : StringTable.NoNullBytes text := by
    simpa [StringTable.NoNullBytes, Fin.forall_iff, Array.mem_iff_getElem] using plain
  simp [InterpSection.visible,StringTable.findNullFrom_none_of_noNullBytes text clean]

end CoupledSupport
