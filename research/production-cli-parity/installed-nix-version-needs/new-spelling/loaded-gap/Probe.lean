import Patchelf.CLI.Flags
open Patchelf.Elf
def main (args : List String) : IO Unit := do
  for path in args do
    let raw ← IO.FS.readBinFile path
    let e := (← IO.ofExcept ((parse raw).mapError reprStr)).elf
    let body := encodeBody e
    IO.println s!"input={raw.size} body={body.size} exact={body == raw}"
