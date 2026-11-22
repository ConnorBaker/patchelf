import ErasedObjects
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases
def main (args : List String) : IO Unit := do
  let file := args.head!
  let b ← IO.FS.readBinFile file
  IO.ofExcept <| do
    let pe ← (parse b).mapError reprStr
    let some a := sourceReady b pe.elf | throw "no cache erasure"
    let ids : List ObjectId := (args.drop 1).map fun x => (25,x.toNat!)
    let old ← packageObjectReads b ids
    let moved ← afterSectionErasure a.n ids
    let post ← ErasedObjects.fromOriginal a moved old
    let fresh ← packageObjectReads (emit b a.x.val) moved
    unless (fresh.meaning (emit b a.x.val)) == old.meaning b && fresh.linked == post.val.linked do throw "actual reader disagreement"
    return ()
  IO.println "admitted; actual fresh fields and linked/mapped values agree"
