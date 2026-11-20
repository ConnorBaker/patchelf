import Patchelf.Elf.ResolutionCache
open Patchelf.Elf
def main (args : List String) : IO Unit := do
  let [src,dst] := args | throw (IO.userError "expected source, destination")
  let b ← IO.FS.readBinFile src
  let e ← IO.ofExcept ((parse b).mapError reprStr)
  let (d,_) ← IO.ofExcept (ResolutionCache.removeWithProgramMap b e.elf)
  IO.FS.writeBinFile dst d
