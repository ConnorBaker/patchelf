import Patchelf.Elf.SectionOps
namespace Patchelf.CLI
open Patchelf.Elf
def commonSysvTable : SysVHashTable := ⟨#[1],#[0,0]⟩
def commonSysvBytes : ByteArray := SysVHashTable.write commonSysvTable
/-- Lookup-only comparison policy: explicitly replaces GNU availability with
one common SysV bucket; ordinary upstream-compatible rename does not call it. -/
def commonSysvRename (after : ElfFile) : Except String ElfFile := do
  let some syms := after.dynsym | throw "missing comparison symbols"
  unless syms.size == 2 do throw "comparison requires one non-null symbol"
  let some di := after.dynamicIdx | throw "missing comparison DYNAMIC"
  let some rows := after.dynamic | throw "missing comparison rows"
  let payload : SectionContent := .raw Layout.ShType.SHT_HASH (by decide) commonSysvBytes
  let result ← match after.sysvHashIdx with
    | some i => pure (after.updateSectionContent i payload,
        rows.filter (·.tag != .gnuHash))
    | none => do
      let some i := after.gnuHashIdx | throw "missing comparison hash"
      pure (after.updateSectionContent i payload,
        rows.map fun row => if row.tag == .gnuHash then {row with tag := .hash} else row)
  return result.1.updateSectionContent di (.dynamic result.2)
end Patchelf.CLI
