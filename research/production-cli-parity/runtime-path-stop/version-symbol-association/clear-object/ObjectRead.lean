import Patchelf.Elf.MappedPathSet
open Patchelf.Elf.ClassView

def main (args : List String) : IO Unit := do
  let [a,b] := args | throw (IO.userError "source target")
  let x ← IO.FS.readBinFile a
  let y ← IO.FS.readBinFile b
  let old ← IO.ofExcept (MappedPathSet.initialObjects x)
  let new ← IO.ofExcept (MappedPathSet.initialObjects y)
  IO.println (old == new)
