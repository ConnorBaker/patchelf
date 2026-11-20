import Patchelf.Elf.PathDynamicAdvance

def main (args : List String) : IO Unit := do
  let [src, dest] := args | throw <| IO.userError "expected input and output paths"
  let bytes ← IO.FS.readBinFile src
  IO.FS.writeBinFile dest (← IO.ofExcept <| Patchelf.Elf.ClassView.advanceLeadingPath bytes)
