import CacheIndexedObjects
import PhysicalOwners
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases MappedPathSet VersionSupport CacheObject
def main (args : List String) : IO Unit := do
  let [file,pos,action] := args | throw (IO.userError "source byte-offset plain|equal|changed")
  let src ← IO.FS.readBinFile file
  let pe ← IO.ofExcept ((parse src).mapError reprStr)
  let some a := sourceReady src pe.elf | throw (IO.userError "source cache owner")
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "source object roles")
  let p := pos.toNat!
  let b := src[p]!
  let ws := if action == "plain" then a.x.val else (⟨p,1⟩,ByteArray.mk #[if action == "equal" then b else b ^^^ 1]) :: a.x.val
  if valid : Licensed src ws [] then
    let u ← IO.ofExcept (candidate src ws s a.v)
    match sourcePlan src ws valid a.n s u with
    | .error msg => IO.println s!"source refused: {msg}"
    | .ok proof => IO.println s!"source passed: note={a.n} objects={proof.locations.objects.length} worlds={u.worlds.length} byte={b}"
  else IO.println "source word assignments conflict"
