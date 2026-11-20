import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  let [file,other] := args | throw (IO.userError "left right")
  let a ← IO.FS.readBinFile file
  let b ← IO.FS.readBinFile other
  let av ← IO.ofExcept (osPathPayloads a)
  let bv ← IO.ofExcept (osPathPayloads b)
  IO.println s!"{a == b} {(av.map fun (k,s) => (k,s.size)).toList} {av == bv} {bv == av}"
