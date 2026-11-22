import Patchelf.CLI.Flags
open Patchelf Patchelf.CLI Patchelf.Elf Patchelf.Elf.ClassView
def main (args : List String) : IO UInt32 := do
  let [file,rawFile,finalFile] := args | return 2
  let src ← IO.FS.readBinFile file
  let e := (← IO.ofExcept ((parse src).mapError parseErrorMessage)).elf
  let some s ← IO.ofExcept (pathNameSource src) | return 3
  let req := "$ORIGIN/../lib".toUTF8
  let raw ← IO.ofExcept (MappedPathSet.moveRawPool src s req true false)
  let out ← IO.ofExcept (moveOrdinaryPool src e req)
  IO.FS.writeBinFile rawFile raw
  IO.FS.writeBinFile finalFile out
  return 0
