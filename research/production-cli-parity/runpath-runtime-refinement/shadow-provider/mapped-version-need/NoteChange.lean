import Patchelf.Elf.ClassCacheNotes
open Patchelf.Elf.ClassView

def main (args : List String) : IO Unit := do
  let [a,b] := args | throw (IO.userError "expected two ELF files")
  let l ← IO.ofExcept (roleNotes (← IO.FS.readBinFile a))
  let r ← IO.ofExcept (roleNotes (← IO.FS.readBinFile b))
  for ((page,roles),(_,after)) in l.zip r do
    IO.println (page,roles.zipWith (· == ·) after)
