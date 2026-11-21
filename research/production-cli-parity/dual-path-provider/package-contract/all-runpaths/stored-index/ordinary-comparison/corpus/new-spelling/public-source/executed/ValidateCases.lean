import Patchelf.CLI.PathRows
open Patchelf.Elf
def main (args : List String) : IO Unit := do
  for f in args do
    let bs ← IO.FS.readBinFile f
    IO.println s!"{f}: {reprStr (validateBytes bs)}"
