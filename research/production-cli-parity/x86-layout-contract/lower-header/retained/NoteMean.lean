import Patchelf.Elf.ClassCacheNotes
open Patchelf.Elf
def main (args : List String) : IO Unit := do
  for f in args do
    let src ← IO.FS.readBinFile f
    let notes ← IO.ofExcept (ClassView.roleNotes src)
    IO.println (repr notes)
