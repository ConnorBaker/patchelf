import Patchelf.Elf.PathVersionPlacement
open Patchelf Elf ClassView MappedPathSet
def main (args : List String) : IO Unit := do
  for p in args do
    let src ← IO.FS.readBinFile p
    let out ← IO.FS.readBinFile p
    let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "source")
    let some t ← IO.ofExcept (pathNameSource out) | throw (IO.userError "target")
    let operands ← IO.mkRef (src,s,out,t)
    let start ← IO.monoNanosNow
    let mut compare := 0
    let mut checksum := 0
    for _ in [:4] do
      let (left,ls,right,rs) ← operands.get
      let old ← IO.ofExcept (initialObjectsAt left ls)
      let fresh ← IO.ofExcept (initialObjectsAt right rs)
      let a ← IO.monoNanosNow
      IO.ofExcept (retainObjectValues left right old fresh)
      unless old == fresh do throw (IO.userError "direct comparison")
      let b ← IO.monoNanosNow
      checksum := checksum+old.1.length+fresh.2.length
      compare := compare+(b-a)
    let stop ← IO.monoNanosNow
    IO.println s!"{p} total-ns={(stop-start)/4} two-comparisons-ns={compare/4} count={checksum}"
