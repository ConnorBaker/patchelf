import Patchelf.CLI.Flags
open Patchelf.CLI Patchelf.Elf ClassView MappedPathSet
private def observe (src target text : ByteArray) : Except String (Bool × Bool × Bool × Bool × Bool) := do
  let some s ← pathNameSource src | throw "no original roles"
  let some t ← pathNameSource target | throw "no target roles"
  let old ← initialObjectsAt src s
  let new ← initialObjectsAt target t
  let pe ← (parse src).mapError reprStr
  let p ← (parse target).mapError reprStr
  return ((PathVersionNeeds.checkAfter src s target t [] {}).isOk,
    (retainObjectValues src target old new).isOk,(retainRuntimeRelocations src target).isOk,
    (← pathProgramPayloads src pe.elf) == (← pathProgramPayloads target p.elf),
    (PathOccurrences.check src s text false target).isOk)
def main (args : List String) : IO Unit := do
  let a::b::variants := args | throw (IO.userError "original baseline variants required")
  let src ← IO.FS.readBinFile a
  let text := ("/lib/" ++ String.ofList (List.replicate 200 'z')).toUTF8
  for f in b::variants do
    let dst ← IO.FS.readBinFile f
    IO.println (repr (f,observe src dst text))
