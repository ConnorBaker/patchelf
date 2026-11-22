import Patchelf.Elf.MappedPathSet
open Patchelf.Elf Patchelf.Elf.ClassView MappedPathSet
def main (args : List String) : IO UInt32 := do
  let [src,mid,out,mode,watch] := args | return 2
  let b ← IO.FS.readBinFile src
  let c ← IO.FS.readBinFile mid
  let some s ← IO.ofExcept (pathNameSource b) | return 3
  let extra := if watch == "yes" then [Span.mk 328 1] else []
  let d ← IO.ofExcept (cleanup b s c extra (mode == "moved"))
  IO.FS.writeBinFile out d
  return 0
