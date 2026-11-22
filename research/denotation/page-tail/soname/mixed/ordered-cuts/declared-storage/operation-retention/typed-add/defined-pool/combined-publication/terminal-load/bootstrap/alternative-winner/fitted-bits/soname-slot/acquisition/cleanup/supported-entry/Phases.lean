import Patchelf.CLI.Flags
import Recorded
open Patchelf CLI Elf ClassView EntryObservation
def main (args : List String) : IO UInt32 := do
  let [before,current,mode,out] := args | return 1
  let src ← IO.FS.readBinFile before
  let dst ← IO.FS.readBinFile current
  let some source ← IO.ofExcept (pathNameSource src) | return 2
  let measure := fun b => do
    let ((i,_,v),rs) ← recorded b
    return ((v >>> i) &&& 1,rs)
  let c := FileConsumer.withReads "entry exit" measure
  let (select,check) := c.prepare src
  let reads := select (if mode=="original" then src else dst)
  let outBytes ← IO.ofExcept (MappedPathSet.cleanup src source dst reads true)
  IO.println s!"{repr reads}; published check {repr (check outBytes)}; original offset={repr (outBytes[328]?)}, relocated={repr (outBytes[65864]?)}"
  IO.FS.writeBinFile out outBytes
  return 0
