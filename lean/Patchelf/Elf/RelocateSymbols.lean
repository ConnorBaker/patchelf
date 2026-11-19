/- Source-indexed relocation of static symbol values after section placement.
   Section identity is the numeric shndx, not a section name. -/
module
public import Patchelf.Elf.Schemas
public import Patchelf.Elf.ElfFile
@[expose] public section
namespace Patchelf.Elf.RelocateSymbols

/-- Normal defined non-TLS values retain their displacement within the same
    allocated section. Undefined, reserved and out-of-owner values stay put. -/
def value (before after : ElfFile) (names : Option StringTable) (s : Symbol) : UInt64 := Id.run do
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

/-- Only value columns in complete ELF64 SYMTAB records can change.
    All other bytes, including names and numeric indices, remain literal. -/
def bytes (before after : ElfFile) (names : Option StringTable) (input : ByteArray) : ByteArray :=
  if input.size % 24 != 0 then input else
  let values := (Array.range (input.size / 24)).map fun i =>
    value before after names (Decode.decodeSym input (i*24))
  ⟨input.data.mapIdx fun i old =>
    if 8 ≤ i % 24 && i % 24 < 16 then
      ((values[i/24]?.getD 0) >>> (8*(i%24-8)).toUInt64).toUInt8
    else old⟩

@[simp] theorem bytes_size : (bytes before after names input).size = input.size := by
  unfold bytes; split
  · rfl
  · simp only [ByteArray.size, Array.size_mapIdx]

/-- Static tables only; DYNSYM rewriting remains in the typed operation.
    Non-executable object formats and nonstandard record strides stay put. -/
def repairSection (before after : ElfFile) (s : Section) : Section :=
  match s.content with
  | .raw ty h data =>
    if ty == Layout.ShType.SHT_SYMTAB && s.entsize.val == 24 &&
        (before.header.objType == 2 || before.header.objType == 3) then
      let names := (before.sections[s.link.toNat]?).bind fun linked =>
        match linked.content with | .strtab st => some st | _ => none
      {s with content := .raw ty h (bytes before after names data)}
    else s
  | _ => s

def apply (before after : ElfFile) : ElfFile :=
  {after with sections := after.sections.map (repairSection before after)}
end Patchelf.Elf.RelocateSymbols
