import Patchelf.Elf.Validate
open Patchelf Elf
namespace DynamicExtent

/-- Actual default validator success implies the declared byte interval exists for every
    positive generic-ABI program file image. Rows with no such image have no byte demand. -/
theorem valid_backing {bs : ByteArray} {pe : ParsedElf} (read : parse bs=.ok pe)
    (ok : validateBytes bs=.ok ()) {p : ProgramHeader} (member : p∈pe.elf.phdrs)
    (kind : p.type∈[Layout.PhType.PT_LOAD,.PT_DYNAMIC,.PT_INTERP,.PT_NOTE,.PT_PHDR,.PT_TLS])
    (positive : 0<p.filesz.val) : p.offset.val+p.filesz.val ≤ bs.size := by
  obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp member
  have h : standardProgramFilesBacked bs.size pe.elf.phdrs = true := by
    cases nope : standardProgramFilesBacked bs.size pe.elf.phdrs <;> try rfl
    simp [validateBytes,read,declaredSectionSupport,nope,bind,Except.bind] at ok
    split at ok <;> first | contradiction | (rename_i o v eq; split at eq <;> contradiction)
  have e := Array.all_eq_true.mp h i hi
  simpa [kind,Nat.ne_of_gt positive] using e

end DynamicExtent
