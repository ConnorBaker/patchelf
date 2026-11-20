import Patchelf.Elf.PathDynamicAdvance
open Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  let [source,address,out] := args | throw <| IO.userError "source got-anchor-decimal output"
  let some n := address.toNat? | throw <| IO.userError "invalid address"
  let src ← IO.FS.readBinFile source
  IO.FS.writeBinFile out (← IO.ofExcept (advanceWithAnchor src (some n)))
