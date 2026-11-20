import Patchelf.Elf.StackPlacement
open Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  let [source,edited,out] := args | throw <| IO.userError "source edited out"
  let original ← IO.FS.readBinFile source
  let bytes ← IO.FS.readBinFile edited
  match retainStartupTable original bytes none with
  | .ok data => IO.FS.writeBinFile out data
  | .error e => throw (IO.userError e)
