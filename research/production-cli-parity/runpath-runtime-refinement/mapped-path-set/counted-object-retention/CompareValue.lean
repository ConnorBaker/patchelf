import Patchelf.Elf.RelocateSymbols
open Patchelf.Elf
namespace Patchelf.Elf
def oldValue (before after : ElfFile) (names : Option StringTable) (s : Symbol) : UInt64 := Id.run do
  let i := s.st_shndx.toNat
  if 0 < i && i < 0xff00 && s.st_info.toNat % 16 != 6 then
    if let some old := before.sections[i]? then
      if let some moved := after.sections[i]? then
        if old.flags &&& 2 != 0 && old.addr != moved.addr then
          if s.st_info.toNat % 16 == 3 && s.st_value.toNat == old.addr.val ||
              old.addr.val ≤ s.st_value.toNat && s.st_value.toNat < old.addr.val + old.shdrSize then
            return (moved.addr.val + (s.st_value.toNat - old.addr.val)).toUInt64
  -- Qualify the linker-defined absolute symbol by linked name and old owner.
  if s.st_shndx == 0xfff1 && s.st_info.toNat % 16 == 1 then
    let name := names.bind (fun st => st.lookup s.st_name.toNat)
    if name.map ByteArray.data == some "_DYNAMIC".toUTF8.data then
      if let some i := before.dynamicIdx then
        if let some old := before.sections[i]? then
          if let some moved := after.sections[i]? then
            if s.st_value.toNat == old.addr.val then return moved.addr.val.toUInt64
  return s.st_value


theorem shared_value_eq : RelocateSymbols.value before after names symbol = oldValue before after names symbol := by
  rfl
#print axioms shared_value_eq
end Patchelf.Elf
