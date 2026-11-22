import CleanCase
open Patchelf Elf ClassView MappedPathSet CLI
def main (args : List String) : IO Unit := do
  let [file,raw,dest] := args | throw (IO.userError "FILE REQUEST DEST")
  let src ← IO.FS.readBinFile file
  let r := do
    let c ← OriginalField.fromOriginal src raw.toUTF8
    OrdinaryImage.cleanFrom src raw.toUTF8 c
  match r with
  | .error why => IO.println s!"refused {why}"
  | .ok q =>
    IO.println s!"clean {q.final.clean.size} row {q.cut.cut}, original state belongs to all actual roles"
    IO.FS.writeBinFile dest q.final.clean
