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
  let some aux := parent.reads[1]? | throw (IO.userError "no auxiliary")
  let loc ← IO.ofExcept (cert.v.runtimeOrigin (some layers) src aux.pos 1)
  let before ← IO.ofExcept (PathVersionNeeds.role src old.view previous)
  for (label,b) in [("equal",src[loc.pos]!),("changed",src[loc.pos]! ^^^ 1)] do
    let writes := (loc,ByteArray.mk #[b]) :: cert.x.val
    let got ← IO.ofExcept (PathVersionNeeds.role (emit src writes) cert.v projected)
    IO.println s!"{label} page={pg} auxVA={aux.pos} file={loc.pos} oldHash={(before[0]!.2.2[0]!).1} newHash={(got[0]!.2.2[0]!).1} equal={(got == before)} sourceAccepted={(CacheRoles.keepNeed src writes old.view cert.v previous projected).isOk}"
