import Patchelf.Elf.Adapter
import Patchelf.Elf.Parser
import Patchelf.Elf.Ops.ReplacePath
open Patchelf Patchelf.Elf
def main (args : List String) : IO Unit := do
  let [file,text] := args | throw (IO.userError "source request")
  let src ← IO.FS.readBinFile file
  match parse src with
  | .error err => IO.println s!"parse error {reprStr err}"
  | .ok pe =>
    let e := pe.elf
    match Adapter.ofElfFile e with
    | .error err => IO.println s!"adapter error {reprStr err}"
    | .ok v =>
      let some rows := e.dynamic | throw (IO.userError "no DYNAMIC")
      let some row := rows.toList.reverse.find? (fun r => r.tag == .runpath || r.tag == .rpath)
        | throw (IO.userError "no path row")
      IO.println s!"parsed {src.size}; selected path tag={row.tag.encodeU64} index={row.value.toNat}; request={reprStr text}"
      match exclusiveSlotAt? src e v row none (some text.toUTF8) with
      | none => IO.println "exclusiveSlotAt? = none"
      | some ((lo,hi),slot) => IO.println s!"exclusiveSlotAt? = some (({lo},{hi}), slot.isSome={slot.isSome})"
