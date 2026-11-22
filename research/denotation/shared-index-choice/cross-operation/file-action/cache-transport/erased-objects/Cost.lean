import ErasedObjects
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases

private def time (work : Unit → Except String Nat) : IO Nat := do
  let start ← IO.monoNanosNow
  let result ← IO.ofExcept (work ())
  let stop ← IO.monoNanosNow
  unless result > 0 do throw (IO.userError "empty sample")
  return stop-start

def main (argv : List String) : IO Unit := do
  for path in argv do
    let b ← IO.FS.readBinFile path
    let pe ← IO.ofExcept ((parse b).mapError reprStr)
    let some a := sourceReady b pe.elf | throw (IO.userError "cache not owned")
    let mid := emit b a.x.val
    for i in [:9] do
      let ids := if i % 2 == 0 then [(25,50)] else [(25,50),(25,47)]
      let old ← IO.ofExcept (packageObjectReads b ids)
      let moved ← IO.ofExcept (afterSectionErasure a.n ids)
      let src := fun () => (ErasedObjects.fromOriginal a moved old).map fun p => p.val.linked.length
      let fresh := fun () => (old.reopen b mid moved).map fun r => r.linked.length
      let full := fun () => (objectLocations a.old b).map List.length
      let selected := fun () => (objectLocationsWith a.old b (2^32) false
        (fun t j => !ids.contains (t,j))).map List.length
      let vals ← (if i%2==0 then [src,fresh,full,selected] else [selected,full,fresh,src]).mapM time
      let durations := if i%2==0 then vals else vals.reverse
      IO.println s!"{path} {i} {durations}"
