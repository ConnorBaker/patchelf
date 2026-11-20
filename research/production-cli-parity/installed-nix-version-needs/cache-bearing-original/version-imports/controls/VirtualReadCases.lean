import PhysicalOwners
import ProjectedRoles
import CacheVirtualRead
open Patchelf.Elf ClassView StoredNeeded ResolutionCache ResolutionCache.Phases
def main (args : List String) : IO Unit := do
  for p in args do
    let src ← IO.FS.readBinFile p
    let pe ← IO.ofExcept ((parse src).mapError reprStr)
    let some ready := sourceReady src pe.elf | throw (IO.userError "source not ready")
    let some raw ← IO.ofExcept (pathNameSource src) | throw (IO.userError "inactive source")
    let worlds ← IO.ofExcept (CacheRoles.worlds src ready.x.val ready.v)
    for (page,layers,origins) in worlds do
      let some old := raw.worlds.find? (fun x => x.1 == page) | throw (IO.userError "world mismatch")
      for (prior,origin) in old.2.zip origins do
        let get := fun tag => dynamicValue prior.rows tag "ambiguous" "missing"
        let mut total := 0
        let mut cells := 0
        for (tag,n) in [(6,24),(5,1),(0x6ffffef5,16),(0x6ffffffe,16),(0x6ffffff0,2),(7,24),(23,24),(6,0)] do
          if let .ok a := get tag then
            let ⟨bytes,_,_⟩ ← IO.ofExcept (CacheRoles.sharedRead src ready.x.val raw.view ready.v prior.layers layers a n)
            total := total+1
            cells := cells+bytes.size
        IO.println s!"{p} page={page} origin={origin} oldSegs={raw.view.segments.size} newSegs={ready.v.segments.size} shared={total} bytes={cells}"
