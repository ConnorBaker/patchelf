import Patchelf.Elf.Validate
open Patchelf.Elf
def main (args : List String) : IO Unit := do
  for name in args do
    let b ← IO.FS.readBinFile name
    match validateBytes b with
    | .ok _ => IO.println s!"{name}: ok"
    | .error e => IO.println s!"{name}: {reprStr e}"
