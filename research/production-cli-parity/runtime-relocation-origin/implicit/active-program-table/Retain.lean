import Patchelf.Elf.ClassPlacement
open Patchelf.Elf
def main (paths : List String) : IO Unit := do
  for p in paths do
    let a ← IO.FS.readBinFile p
    let b ← IO.FS.readBinFile (p++"-intervene")
    IO.println s!"{System.FilePath.fileName p} {repr (ClassView.retainRuntimeRelocations a b)}"
