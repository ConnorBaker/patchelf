import Patchelf.Elf.FileTrailer
open Patchelf.Elf
def main (args : List String) : IO Unit := do
  let [s,t,o] := args | throw (IO.userError "src old-output restored")
  let src ← IO.FS.readBinFile s
  let out ← IO.FS.readBinFile t
  let a := (← IO.ofExcept ((parse src).mapError reprStr)).elf
  let b := (← IO.ofExcept ((parse out).mapError reprStr)).elf
  let parts := FileTrailer.split src a
  let own := FileTrailer.ownership out b
  let restored ← IO.ofExcept (FileTrailer.restore src a parts out)
  IO.println (repr (src.size,out.size,parts.body.size,parts.holes.filter (FileTrailer.hasData src) |>.size,
    own.stop, own.recordsEnd, FileTrailer.backedTail a b out.size own.stop, restored.size))
  IO.FS.writeBinFile o restored
