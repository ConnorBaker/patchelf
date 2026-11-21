import Patchelf.Elf.Validate
open Patchelf.Elf
def main (args : List String) : IO Unit := do
  for f in args do
    let b ← IO.FS.readBinFile f
    IO.println s!"{f} {repr (validateBytes b)}"
