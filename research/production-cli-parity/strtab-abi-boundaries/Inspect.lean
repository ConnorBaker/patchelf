import Patchelf.Elf.Validate
open Patchelf Patchelf.Elf
def main (args : List String) : IO Unit := do
  for file in args do
    let b ← IO.FS.readBinFile file
    match parse b with
    | .ok _ => IO.println s!"{file} parse OK"
    | .error e => IO.println s!"{file} parse {repr e}"
    IO.println s!"  validate {repr (validateBytes b)}"
