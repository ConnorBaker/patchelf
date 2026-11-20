import Patchelf.Elf.ResolutionCache

def main (args : List String) : IO Unit := do
  let [source, destination] := args | throw <| IO.userError "expected SOURCE OUTPUT"
  let src ← IO.FS.readBinFile source
  let parsed ← IO.ofExcept ((Patchelf.Elf.parse src).mapError reprStr)
  let out ← IO.ofExcept (Patchelf.Elf.ResolutionCache.remove src parsed.elf)
  IO.FS.writeBinFile destination out
