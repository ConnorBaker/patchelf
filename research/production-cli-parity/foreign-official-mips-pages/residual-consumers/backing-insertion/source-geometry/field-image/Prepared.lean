import Patchelf.Elf.ClassPathSlot
open Patchelf Elf ClassView
def main (args : List String) : IO Unit := do
  let [file,dest] := args | throw (IO.userError "source destination")
  let src ← IO.FS.readBinFile file
  let text := "/nonexistent:$ORIGIN/libs".toUTF8
  let .placed image finish ← IO.ofExcept (prepareInsertion src text 15 false none 4096 false true none false false true) |
    throw (IO.userError "no placement")
  let raw ← IO.ofExcept image.emit
  let final ← IO.ofExcept (finish raw)
  let actual ← IO.ofExcept (setClassPath src text true none 4096 false)
  unless src == image.staged && raw == final && final == actual do throw (IO.userError "output differs")
  IO.FS.writeBinFile dest actual
  IO.println (image.cut,image.advance,image.operations.writes.size,actual.size)
