import Patchelf.CLI.Flags
open Patchelf.Elf.ClassView
def main (paths : List String) : IO Unit := do
  for name in paths do
    let b ← IO.FS.readBinFile name
    let v ← IO.ofExcept (view b)
    let notes ← IO.ofExcept (v.runtimeCacheNotes b)
    IO.println s!"{name} {notes.length}"
