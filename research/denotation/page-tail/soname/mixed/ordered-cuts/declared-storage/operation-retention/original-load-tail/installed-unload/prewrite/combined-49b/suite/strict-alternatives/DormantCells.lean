import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView
def main (args : List String) : IO Unit := do
  let src ← IO.FS.readBinFile args[0]!
  let raw ← IO.FS.readBinFile args[1]!
  let selected ← IO.ofExcept (InitialLoadTail.fromImage src)
  let old := InitialLoadTail.place selected raw
  let result := do
    let out ← InitialLoadTail.placeWith true selected raw
    InitialLoadTail.retain selected (← view out) out
    return (out[65424]!,out[65432]!)
  IO.println s!"{old.isOk} {repr result}"
