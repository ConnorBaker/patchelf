import Patchelf.Elf.Encoder
import Patchelf.Elf.Parser
open Patchelf.Elf

private def geometry (e : ElfFile) :=
  (e.header.phoff.val, e.header.shoff.val, e.phdrs.map fun p =>
    (p.type, p.offset.val, p.vaddr.val, p.align.val),
   e.interpIdx, e.dynamicIdx, e.sections.map fun s =>
    (s.type, s.offset.val, s.encodedSize, s.shdrSize))

private def names (e : ElfFile) : Option (Array (Option ByteArray)) := do
  let entries ← e.dynamic
  let pool ← e.dynstr
  return (entries.filter (·.isStringRef)).map fun d => pool.lookup d.value.toNat

def main (args : List String) : IO Unit := do
  for path in args do
    let .ok parsed := parse (← IO.FS.readBinFile path) | throw <| IO.userError "source parse"
    let e := parsed.elf
    let some dyn := e.dynamic | throw <| IO.userError "source DYNAMIC"
    let some idx := e.dynamicIdx | throw <| IO.userError "source DYNAMIC section"
    let applyMap := fun (f : DynEntry → DynEntry) => e.updateSectionContent idx (.dynamic (dyn.map f))
    let tag := applyMap fun d => if d.tag == .null then {d with tag := .debug} else d
    let index := applyMap fun d => if d.isStringRef then {d with value := 0} else d
    let moved := {e with phdrs := e.phdrs.map fun p => if p.type == Layout.PhType.PT_DYNAMIC
      then {p with offset := ⟨p.offset.val + 1⟩} else p}
    let observe := fun (t : ElfFile) =>
      [geometry e == geometry t, names e == names t, decide t.IsValid, decide t.IsLoadable,
       decide t.spliceRegionsDisjoint, decide t.ptDynamicAgreement]
    let tests := [(e,[true,true,true,true,true,true]),
      (syncDtAddrTagsInFile e,[true,true,true,true,true,true]),
      (syncDtStrszInFile e,[true,true,true,true,true,true]),
      (tag,[true,true,false,false,true,true]), (index,[true,false,true,true,true,true]),
      (moved,[false,true,true,false,true,false])]
    for (actual, wanted) in tests do
      let found := observe actual
      unless found == wanted do throw <| IO.userError s!"{path}: {found} expected {wanted}"
    IO.println s!"{path} rows={dyn.size} cases={tests.length} all checks passed"
