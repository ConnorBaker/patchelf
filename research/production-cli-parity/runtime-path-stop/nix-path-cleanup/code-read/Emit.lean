import Patchelf.Elf.MappedPathSet
import Patchelf.CLI.PathSet
open Patchelf.Elf.ClassView

def main (args : List String) : IO Unit := do
  let [input,output] := args | throw (IO.userError "expected input and output")
  let src ← IO.FS.readBinFile input
  let text := "$ORIGIN/new".toUTF8
  let source ← IO.ofExcept (pathNameSource src)
  let ordinary := Patchelf.CLI.PathSet.ordinary src text false 4096 false
  let out ← IO.ofExcept (MappedPathSet.chooseSet src source text false ordinary)
  IO.FS.writeBinFile output out
