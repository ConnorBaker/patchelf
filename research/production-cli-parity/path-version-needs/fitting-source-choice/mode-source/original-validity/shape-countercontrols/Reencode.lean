import ModePublication
open Patchelf.Elf
def main (args : List String) : IO Unit := do
  let [source,dest] := args | throw (IO.userError "SOURCE DEST")
  let data ← IO.FS.readBinFile source
  let pe ← IO.ofExcept ((parse data).mapError reprStr)
  IO.FS.writeBinFile dest (encode pe.elf)
