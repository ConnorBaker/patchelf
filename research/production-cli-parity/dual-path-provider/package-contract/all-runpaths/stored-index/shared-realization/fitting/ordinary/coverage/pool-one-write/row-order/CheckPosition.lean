import Patchelf.Elf.MappedPathSet
open Patchelf.Elf ClassView MappedPathSet

def main (args : List String) : IO Unit := do
  let action :: source :: files := args | throw (IO.userError "move/check/cuts SOURCE FILE...")
  let src ← IO.FS.readBinFile source
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "no source roles")
  let raw := "$ORIGIN/../lib".toUTF8
  if action == "cuts" then
    for file in files do
      let out ← IO.FS.readBinFile file
      IO.println (check src s raw true out).isOk
    return
  let [file] := files | throw (IO.userError "move/check SOURCE FILE")
  if action == "move" then
    let out ← IO.ofExcept (moveRawPool src s raw true)
    IO.FS.writeBinFile file out
  else
    let out ← IO.FS.readBinFile file
    let some t ← IO.ofExcept (pathNameSource out) | throw (IO.userError "no output roles")
    IO.println s!"requested={normalize t.meaning == setMeaning s.meaning raw true} policies={policies t == policies s}"
    let before ← IO.ofExcept (initialObjectsAt src s)
    let target ← IO.ofExcept (initialObjectsAt out t)
    IO.println s!"objects={before == target} relocations={(retainRuntimeRelocations src out).isOk} versions={(PathVersionNeeds.check src s out t).isOk}"
    match check src s raw true out with
    | .ok b => IO.println s!"check={b == out}"
    | .error why => IO.println s!"check refused: {why}"
