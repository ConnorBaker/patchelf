import Patchelf.Elf.MappedPathSet
open Patchelf.Elf.ClassView

def main (args : List String) : IO Unit := do
  let [src, operand, dst] := args | throw (IO.userError "expected source operand output")
  let bytes ← IO.FS.readBinFile src
  let raw ← IO.FS.readBinFile operand
  let some roles ← IO.ofExcept (pathNameSource bytes) | throw (IO.userError "missing")
  let out ← IO.ofExcept (MappedPathSet.moveRawPool bytes roles raw false >>= MappedPathSet.checkRaw bytes roles raw false)
  IO.FS.writeBinFile dst out
