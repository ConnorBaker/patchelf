import Witness
open Patchelf.Elf.ClassView Patchelf.Research.Apps

def main (args : List String) : IO Unit := do
  let [input,a,b,n] := args | throw (IO.userError "INPUT VA LENGTH ROW_COUNT")
  let some va := a.toNat? | throw (IO.userError "invalid address")
  let some len := b.toNat? | throw (IO.userError "invalid length")
  let some count := n.toNat? | throw (IO.userError "invalid row count")
  let src ← IO.FS.readBinFile input
  let _ ← IO.ofExcept (original src [⟨va,len⟩] "$ORIGIN/new".toUTF8 count)
  IO.println "source-qualified stored edit and re-elected application bytes"
