import PhysicalOwners
import Patchelf.CLI
open Patchelf.Elf ClassView StoredNeeded ResolutionCache ResolutionCache.Phases
def main (args : List String) : IO Unit := do
  for path in args do
    let src ← IO.FS.readBinFile path
    let pe ← IO.ofExcept ((parse src).mapError reprStr)
    let some ready := sourceReady src pe.elf | throw (IO.userError "source declined")
    let (out,_,_) ← IO.ofExcept (prepareEdit src pe.elf)
    let v ← IO.ofExcept (view out)
    let rows ← IO.ofExcept (v.noteMeanings out)
    let caches ← IO.ofExcept (v.runtimeCacheNotes out)
    unless out == emit src ready.x.val && rows == ready.after && caches.isEmpty do
      throw (IO.userError "source prediction differs from emitted interpretation")
    IO.println (repr (path,ready.x.val.length,out.size,rows.toList.map List.length))
