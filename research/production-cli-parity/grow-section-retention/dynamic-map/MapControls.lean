import Patchelf.Elf.Encoder
import Patchelf.Elf.Parser
open Patchelf.Elf

def main (args : List String) : IO Unit := do
  for path in args do
    let .ok parsed := parse (← IO.FS.readBinFile path) | throw <| IO.userError "source parse"
    let e := parsed.elf
    let some dyn := e.dynamic | throw <| IO.userError "no selected DYNAMIC"
    let some i := e.dynamicIdx | throw <| IO.userError "no DYNAMIC section"
    let some ds := e.dynstr | throw <| IO.userError "no selected string pool"
    let applyMap := fun (f : DynEntry → DynEntry) => e.updateSectionContent i (.dynamic (dyn.map f))
    let badIndex := applyMap fun d => if d.isStringRef then {d with value := ds.bytes.size.toUInt64} else d
    let badStop := applyMap fun d => if d.tag == .null then {d with tag := .debug} else d
    let altIndex := applyMap fun d => if d.isStringRef then {d with value := 0} else d
    let rows := [decide e.IsValid, decide (syncDtAddrTagsInFile e).IsValid,
      decide (syncDtStrszInFile e).IsValid, decide badIndex.dynamicTerminated,
      decide badIndex.dynamicStringRefsValid, decide badIndex.IsValid,
      decide badStop.dynamicTerminated, decide badStop.dynamicStringRefsValid,
      decide badStop.IsValid, decide altIndex.IsValid]
    unless rows == [true,true,true,true,false,false,false,true,false,true] do
      throw <| IO.userError s!"unexpected {rows}"
    unless dyn.any (fun d => d.isStringRef && d.value != 0) do throw <| IO.userError "vacuous string control"
    IO.println s!"{path} entries={dyn.size} pool={ds.bytes.size} results={rows}"
