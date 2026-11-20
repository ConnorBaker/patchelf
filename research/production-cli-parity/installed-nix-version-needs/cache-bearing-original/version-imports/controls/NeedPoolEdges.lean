import PhysicalOwners
import CacheNeed
open Patchelf.Elf ClassView StoredNeeded ResolutionCache ResolutionCache.Phases MappedRequirements
def main (args : List String) : IO Unit := do
  let src ← IO.FS.readBinFile args[0]!
  let pe ← IO.ofExcept ((parse src).mapError reprStr)
  let some cert := sourceReady src pe.elf | throw (IO.userError "cache resource refused")
  let some old ← IO.ofExcept (pathNameSource src) | throw (IO.userError "inactive source")
  let (pg,layers,origins) :: _ ← IO.ofExcept (CacheRoles.worlds src cert.x.val cert.v) | throw (IO.userError "no world")
  let some (_,roles) := old.worlds.find? (fun w => w.1 == pg) | throw (IO.userError "missing old world")
  let some previous := roles[0]? | throw (IO.userError "missing original role")
  let r ← IO.ofExcept (CacheRoles.runtimeRead src cert.x.val cert.valid cert.v layers origins[0]! previous.rows.size)
  let projected := {previous with layers:=layers, rows:=r.rows, pool:=r.pool}
  let entries ← IO.ofExcept (demandRows old.view src previous.layers previous.rows previous.pool)
  let some parent := entries[0]? | throw (IO.userError "no parent")
  let some row := previous.rows.find? (fun row => row.1 == 29 || row.1 == 15)
    | throw (IO.userError "no path row")
  let poolArea ← IO.ofExcept (cert.v.runtimeOrigin (some layers) src r.poolAddr r.pool.size)
  let before ← IO.ofExcept (PathVersionNeeds.role src old.view previous)
  for (label,index) in [("original-provider",parent.providerIndex),("original-path",row.2)] do
    let pos := poolArea.pos+index
    let ws := (⟨pos,1⟩,ByteArray.mk #[src[pos]! ^^^ 1]) :: cert.x.val
    let output := emit src ws
    let (_,pool) ← IO.ofExcept (cert.v.mappedPool output layers r.rows)
    let targetRole := {projected with pool:=pool}
    let after ← IO.ofExcept (PathVersionNeeds.role output cert.v targetRole)
    let val := (← IO.ofExcept (RuntimePathStop.originalSpan src ws poolArea)).val
    let sourceRole := {projected with pool:=val}
    IO.println s!"{label} va={r.poolAddr+index} offset={pos} poolChanged={(pool != previous.pool)} predictedPool={(val == pool)} equalDemands={(before == after)} qualifier={(CacheRoles.keepNeed src ws old.view cert.v previous sourceRole).isOk}"
