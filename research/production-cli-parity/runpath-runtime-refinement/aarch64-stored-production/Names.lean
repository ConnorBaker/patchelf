import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf.ClassView
private def namesAt (file : ByteArray) := do
  let v ← view file
  let (_,_,pool,table) ← storedLayout v file
  StoredRunpath.names v.format (table.file.bytes file) (pool.file.bytes file)
def main (args : List String) : IO Unit := do
  let [s,t] := args | throw (IO.userError "source target")
  let src ← IO.FS.readBinFile s
  let dst ← IO.FS.readBinFile t
  let a ← IO.ofExcept (namesAt src)
  let b ← IO.ofExcept (namesAt dst)
  IO.println s!"{a.size} {b.size} {a == b}"
#print axioms Patchelf.Elf.ClassView.setClassPath_stored
