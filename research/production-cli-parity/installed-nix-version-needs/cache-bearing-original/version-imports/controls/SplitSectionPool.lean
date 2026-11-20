import Patchelf.Elf.FileTrailer
import ErasedVersionSections
import PhysicalOwners
open Patchelf.Elf ClassView StoredNeeded ResolutionCache ResolutionCache.Phases CacheRoles
private def readRoots (bs : ByteArray) := do
  let some names ← pathNameSource bs | throw "inactive source"
  PathVersionNeeds.atSource bs names
def main (args : List String) : IO Unit := do
  let src ← IO.FS.readBinFile args[0]!
  let pe ← IO.ofExcept ((parse src).mapError reprStr)
  let body := (FileTrailer.split src pe.elf).body
  let some a := sourceReady body pe.elf | throw (IO.userError "cache qualification refused")
  let _ ← IO.ofExcept (keepVersionSections a)
  let old ← IO.ofExcept (readRoots body)
  let fresh ← IO.ofExcept (readRoots (emit body a.x.val))
  for (label,m) in [("original",old),("emitted",fresh)] do
    IO.println s!"{label}: section first per group={m.1.map fun (ds : List PathVersionNeeds.Demand) => ds.head?.map (fun (d : PathVersionNeeds.Demand) => String.fromUTF8? d.1)}"
    IO.println s!"{label}: runtime first per page and role={m.2.map fun (w : Nat × List (List PathVersionNeeds.Demand)) => (w.1,w.2.map fun (ds : List PathVersionNeeds.Demand) => ds.head?.map (fun (d : PathVersionNeeds.Demand) => String.fromUTF8? d.1))}"
  IO.println s!"cacheReady=true keepVersionSections=true entireMeaningEqual={old==fresh}"
