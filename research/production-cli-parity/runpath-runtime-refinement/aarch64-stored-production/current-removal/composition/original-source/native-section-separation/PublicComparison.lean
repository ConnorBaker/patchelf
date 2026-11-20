import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf.ClassView

def main (args : List String) : IO Unit := do
  let [original,output,text] := args | throw (IO.userError "original output text")
  let src ← IO.FS.readBinFile original
  let normal ← IO.FS.readBinFile output
  let middle ← IO.ofExcept (setClassPath src text.toUTF8 false none 4096 false)
  IO.println s!"sameBytes={middle == normal}"
  let actual ← IO.ofExcept (StoredRunpath.observe normal)
  let pureRead ← IO.ofExcept (StoredRunpath.observe middle)
  IO.println s!"sameBytes={middle == normal} sameRegisteredRead={actual == pureRead} names={actual.2.size}"
