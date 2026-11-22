import WireExtent
import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView MappedPathSet
namespace DynamicExtent

theorem checked_append_backing {src ready : ByteArray} {e : ElfFile} {s : PathNameSource}
    {append : PathStrings → ByteArray} {named : ByteArray}
    (accepted : checkAppendReady src ready e s append named=.ok ())
    {pe : ParsedElf} (read : parse ready=.ok pe) {p : ProgramHeader} (member : p∈pe.elf.phdrs)
    (kind : p.type∈[Layout.PhType.PT_LOAD,.PT_DYNAMIC,.PT_INTERP,.PT_NOTE,.PT_PHDR,.PT_TLS])
    (positive : 0<p.filesz.val) : p.offset.val+p.filesz.val ≤ ready.size := by
  apply valid_backing read _ member kind positive
  cases h : validateBytes ready with
  | ok u => rfl
  | error why => simp [checkAppendReady,h,Except.mapError,bind,Except.bind] at accepted
end DynamicExtent
