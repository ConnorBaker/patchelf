import ImportReadBatch
import CacheVirtualRead
import PhysicalOwners
import RoleAcquisition
open Patchelf.Elf ClassView StoredNeeded ResolutionCache ResolutionCache.Phases VersionSupport PathVersionNeeds CacheRoles
def main (args : List String) : IO Unit := do
  let src ← IO.FS.readBinFile args[0]!
  let pe ← IO.ofExcept ((parse src).mapError reprStr)
  let some a := sourceReady src pe.elf | throw (IO.userError "cache qualifier refused")
  let some old ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing source")
  let proposed ← IO.ofExcept (worlds src a.x.val a.v)
  let cell ← IO.ofExcept (licensedCell src a.x.val)
  for (pg,layers,origins) in proposed do
    let some before := old.worlds.find? (fun w => w.1 == pg) | throw (IO.userError "missing world")
    for (origin,k) in origins.zipIdx do
      let some prev := before.2[k]? | throw (IO.userError "missing role")
      let r ← IO.ofExcept (runtimeRead src a.x.val a.valid a.v layers origin prev.rows.size)
      let ⟨fresh,_⟩ ← IO.ofExcept (acquireRole r)
      let ⟨fmt⟩ ← IO.ofExcept (Patchelf.Research.Soname.demand (a.v.format = old.view.format) "different formats")
      let ⟨names⟩ ← IO.ofExcept (Patchelf.Research.Soname.demand (fresh.symbols = prev.symbols) "different names")
      let ⟨uses⟩ ← IO.ofExcept (Patchelf.Research.Soname.demand (fresh.uses = prev.uses) "different demands")
      let ⟨rootsOk⟩ ← IO.ofExcept (Patchelf.Research.Soname.demand (roots fresh = roots prev) "different roots")
      let ⟨defs⟩ ← IO.ofExcept (Patchelf.Research.Soname.demand (defRoots fresh = defRoots prev) "different definition roots")
      let _ ← IO.ofExcept (keepImports src a.x.val old.view a.v prev fresh fmt names uses rootsOk defs
        (importReadBatch src a.x.val old.view a.v prev fresh cell))
      IO.println s!"world={pg} role={k} uses={prev.uses.size} versionDefinitionRoots={(defRoots prev).size} certified"
      (← IO.getStdout).flush
