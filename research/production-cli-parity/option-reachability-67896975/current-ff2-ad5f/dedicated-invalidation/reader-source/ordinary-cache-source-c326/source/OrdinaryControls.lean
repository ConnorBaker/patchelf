import OrdinaryCacheSource
open Patchelf Elf ClassView StoredNeeded CLI CacheRemoval
def same [BEq α] : Except String α → Except String α → Bool
  | .ok a,.ok b => a==b
  | .error a,.error b => a==b
  | _,_ => false
 def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    match ordinaryCacheSource src with
    | .error e => IO.println s!"{file}: source declined: {e}"
    | .ok proof =>
      let q ← IO.ofExcept (removeMipsOrPrimary src MipsRemoval.libs false)
      let out ← IO.ofExcept (cacheRemovalPublication src q (replacementAlternative MipsRemoval.args src) true)
      let roles := publishedMipsRoles MipsRemoval.args (MipsRemoval.opts false) src out MipsRemoval.action
      let named := (do (←view out).dynamicStrings out)
      let direct := (do let v ←view out; runtimeStrings v out)
      let expected : Except String (Array (Nat×ByteArray)) := Except.ok (keptDynamicStrings MipsRemoval.libs false proof.primary.before)
      let absent := ((noRuntimeCache out.size).run out).isOk
      let notes := same (retainedNotes out) (retainedNotes src)
      IO.println s!"{file}: source accepted; actual dependency={q==emit src proof.primary.words}; publication={out==proof.final}; roles={roles.isOk}; final-linked={same named expected}; final-direct={same direct expected}; cache-free={absent}; notes={notes}; size={out.size}"
      if q != emit src proof.primary.words || out != proof.final || !roles.isOk || !(same named expected) || !(same direct expected) || !absent || !notes then
        throw (IO.userError "actual command-stage mismatch")
