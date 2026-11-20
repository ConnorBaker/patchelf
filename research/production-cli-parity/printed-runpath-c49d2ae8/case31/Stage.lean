import Patchelf.Elf.MappedPathSet
open Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  for file in args do
    let bytes ← IO.FS.readBinFile file
    let result := MappedPathSet.initialObjects bytes
    match result with
    | .ok _ => IO.println s!"{file}: acquired"
    | .error e => IO.println s!"{file}: {e}"
