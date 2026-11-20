import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf.ClassView.StoredRunpath
def main (args : List String) : IO Unit := do
  let [s,t] := args | throw (IO.userError "source target")
  let (a,_) ← IO.ofExcept (read (← IO.FS.readBinFile s))
  let (b,_) ← IO.ofExcept (read (← IO.FS.readBinFile t))
  IO.println s!"{a.names.size} {b.names.size} {a.names == b.names}"
#print axioms set_fresh
