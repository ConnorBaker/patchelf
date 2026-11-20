import Patchelf.Elf.Validate
open Patchelf.Elf
def main (args : List String) : IO Unit := do
  for path in args do
    let b ← IO.FS.readBinFile path
    IO.println s!"{path} valid={(validateBytes b).isOk} loadable={decide (IsLoadableBytes b)}"
