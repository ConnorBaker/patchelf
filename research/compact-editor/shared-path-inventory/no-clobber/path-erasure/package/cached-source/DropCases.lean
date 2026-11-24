import Original
import PathConstruction

open Editor Header CachedSource ResolutionNote
#print axioms CachedSource.remove
#print axioms CachedSource.Removed.resume
#print axioms CachedSource.Removed.unmarked

#eval show IO Unit from do
  for (label, licensed, ordinary) in [("cached", true, true), ("reordered", true, true),
      ("last", false, true), ("referenced", false, false)] do
    let src ← IO.FS.readBinFile (label ++ ".so")
    let certificate := CachedSource.remove src
    let result := ResolutionNote.drop src
    unless certificate.isSome == licensed && result.toOption.isSome == ordinary do
      throw <| IO.userError s!"{label}: unexpected admission"
    if let .error message := result then
      unless message == "cache section has another owner" do throw <| IO.userError message
    if let some r := certificate then
      let mid := emit src r.ws
      unless result.toOption == some mid && r.names.length == 6 && r.originalScope.2.size == 273 do
        throw <| IO.userError "wrong erasure, role roster or section-name pool"
      IO.FS.writeBinFile (label ++ ".dropped") mid
      let target := (← IO.getEnv "SHRINK_TARGET").get!.toUTF8
      let req := Dynamic.setSearchPath false target
      let some w := FitPath.assignment mid target r.names false | throw <| IO.userError "assignment refused"
      let predicted := emit mid w.val.2
      unless (inspect predicted).toOption == some (⟨none,[]⟩ : Views) do throw <| IO.userError "old note survived"
      for keep in [false, true] do
        let k := fun x => Dynamic.edit x req none keep
        unless (k mid).toOption == some predicted && (ResolutionCache.edit src (fun _ => pure true) k).toOption == some predicted do
          throw <| IO.userError s!"{label}: changed SHRINK, keep={keep}"
      IO.FS.writeBinFile (label ++ ".expected") predicted
      let positions := fun (ws : Writes) => ws.map fun (i,b) => (i,b.size)
      IO.println s!"{label} drop={positions r.ws} path={positions w.val.2}"
