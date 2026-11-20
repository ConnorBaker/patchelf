import Patchelf.Elf.ClassPlacement
open Patchelf.Elf.ClassView

def main (args : List String) : IO Unit := do
  let [a,b] := args | throw (IO.userError "expected two input paths")
  let src ← IO.FS.readBinFile a
  let dst ← IO.FS.readBinFile b
  IO.println (repr (retainRuntimeRelocations src dst))
