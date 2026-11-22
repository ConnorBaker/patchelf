import Patchelf.CLI.Flags
open Patchelf.Elf
def main (args : List String) : IO Unit := do
  let [original, output, dest] := args | throw (IO.userError "expected original candidate destination")
  let src ← IO.FS.readBinFile original
  let candidate ← IO.FS.readBinFile output
  let e := (← IO.ofExcept ((parse src).mapError reprStr)).elf
  let t := (← IO.ofExcept ((parse candidate).mapError reprStr)).elf
  let initial := FileTrailer.split src e
  let current := FileTrailer.split candidate t
  let out ← IO.ofExcept (FileTrailer.restore src e initial current.body)
  IO.println s!"in {src.size}-{initial.body.size} selected {candidate.size}-{current.body.size} out {out.size} equal={candidate == out}"
  IO.FS.writeBinFile dest out
