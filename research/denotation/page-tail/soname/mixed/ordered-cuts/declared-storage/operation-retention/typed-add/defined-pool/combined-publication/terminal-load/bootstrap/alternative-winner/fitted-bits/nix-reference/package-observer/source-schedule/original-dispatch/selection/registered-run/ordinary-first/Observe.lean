import Patchelf.CLI.Flags
open Patchelf Elf ClassView MappedPathSet CLI
def main (argv : List String) : IO UInt32 := do
  let [file,dest,txt] := argv | return 2
  let src ← IO.FS.readBinFile file
  let out ← IO.FS.readBinFile dest
  let raw := txt.toUTF8
  let .ok (some s) := pathNameSource src | return 3
  let .ok (some t) := pathNameSource out | return 4
  let .ok e := parse src | return 5
  let req := (PathOccurrences.goal src s raw false).toOption == some (normalize t.meaning)
  let object := do retainObjectValues src out (← initialObjectsAt src s) (← initialObjectsAt out t)
  let op := do
    let original ← osPathPayloads src
    need (original == (← osPathPayloads out)) "OS payload"
  IO.println (reprStr [req, (PathVersionNeeds.check src s out t).isOk, object.isOk, op.isOk,
    (retainRuntimeRelocations src out).isOk, (validateBytes out).isOk,
    (restorePoolReaders src e.elf out).toOption == some out,(checkMappedNotes e.elf src out).isOk])
  return 0
