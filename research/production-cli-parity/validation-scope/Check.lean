import Patchelf.Elf.Validate
open Patchelf.Elf
def main (args : List String) : IO Unit := do
  for file in args do
    let bytes ← IO.FS.readBinFile file
    IO.println s!"IsLoadableBytes={decide (IsLoadableBytes bytes)}, validateBytes={repr (validateBytes bytes)}"
