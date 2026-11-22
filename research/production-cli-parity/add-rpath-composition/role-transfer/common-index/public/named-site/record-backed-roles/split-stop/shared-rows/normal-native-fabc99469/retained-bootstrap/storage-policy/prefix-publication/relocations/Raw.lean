import PrefixOriginal
open Patchelf Elf ClassView StoredNeeded PrefixAdd
def main (args : List String) : IO Unit := do
  let [i,arg,o] := args | throw (IO.userError "input operand output")
  let src ← IO.FS.readBinFile i
  let p ← IO.ofExcept (original src arg.toUTF8 "dst" i)
  IO.FS.writeBinFile o (emit src p.q.ws)
