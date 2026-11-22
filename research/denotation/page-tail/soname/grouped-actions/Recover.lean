import Patchelf.CLI.Flags
open Patchelf.Elf
def main (args : List String) : IO Unit := do
  let [original, emitted, dest] := args | throw (IO.userError "expected three files")
  let b ← IO.FS.readBinFile original
  let p := (← IO.ofExcept ((parse b).mapError reprStr)).elf
  let out ← IO.FS.readBinFile emitted
  IO.FS.writeBinFile dest (← IO.ofExcept (FileTrailer.restore b p (FileTrailer.split b p) out))
