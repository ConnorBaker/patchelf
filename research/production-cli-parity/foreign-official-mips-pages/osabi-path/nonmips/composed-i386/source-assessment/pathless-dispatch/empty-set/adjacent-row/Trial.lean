import Adjacent
open Patchelf Elf ClassView I386Adjacent

def main (args : List String) : IO Unit := do
  let [src,dest] := args | throw (IO.userError "input output")
  let bytes ← IO.FS.readBinFile src
  let claim ← IO.ofExcept (acquire bytes)
  IO.println s!"{repr (claim.words.map Prod.fst)}"
  IO.FS.writeBinFile dest claim.bytes
