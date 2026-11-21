import Patchelf.Elf.ClassPathSlot
open Patchelf Elf ClassView
def main (args : List String) : IO Unit := do
  let [p] := args | throw (IO.userError "source")
  let src ← IO.FS.readBinFile p
  let v ← IO.ofExcept (view src)
  let middle ← IO.ofExcept (v.pathRoom src)
  IO.println (repr ((List.range src.size).filter fun i => src[i]? != middle[i]?))
