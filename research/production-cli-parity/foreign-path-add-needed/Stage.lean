import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.CLI
def main (args : List String) : IO Unit := do
  let [file,path,lib,out] := args | throw (IO.userError "expected input path library output")
  let input ← IO.FS.readBinFile file
  let bytes ← IO.ofExcept (pathWithNeededStorage input path.toUTF8 [lib.toUTF8] false 4096 false)
  IO.FS.writeBinFile out bytes
