import FirstPublicationPrior
open Editor Header Dynamic Wheel
open private Image Image.strtab retainIndices place expected held from Editor.Dynamic
private def decision (src : ByteArray) (req : Request) : Option (Nat × Nat × Option (Nat × Bool) × Nat × Nat) := do
  let a ← (nameAssignment src req false).toOption
  let ix ← (retainIndices src a.pool a.support.2 a.rs req false a.tags).toOption
  let move ← (place a.v src a.pool none (some a.support) false).toOption
  let ws := ix ++ a.clean.map (fun (i,b) => ((Image.strtab a.v).file.pos+i,b)) ++ move
  let g ← predicted src ws
  let out := emit src ws
  let chosen := (expected a.v g.val src out a.rs req a.support.2 a.clean).map (fun (old,_) => (old.length,held out old))
  return (a.clean.length,move.length,chosen,(Image.strtab a.v).file.pos,(Image.strtab g.val).file.pos)
#eval show IO Unit from do
  let dir := (← IO.getEnv "PACKAGE").get!
  let long := "$ORIGIN/a-longer-provider-directory"
  for (tag,source,dest,text,force,before,after,registered) in [
      ("fitting RUNPATH","import","fit-runpath","$ORIGIN/new",false,true,true,true),
      ("fitting RPATH","import","fit-rpath","$ORIGIN/new",true,true,true,false),
      ("growing RUNPATH","import","grow-runpath",long,false,false,true,true),
      ("growing RPATH","import","grow-rpath",long,true,false,true,false),
      ("shared RUNPATH","shared","shared-runpath","a_very_big_rpath_that_is_larger_than_original",false,false,false,false),
      ("shared RPATH","shared","shared-rpath","a_very_big_rpath_that_is_larger_than_original",true,false,false,false),
      ("split agrees","agree","agree-runpath",long,false,false,true,false),
      ("split differs","refuse","refuse-runpath",long,false,false,true,false)] do
    let read := fun file => IO.FS.readBinFile (dir++"/"++file++".so")
    let src ← read source
    let out ← read dest
    let req := setSearchPath force text.toUTF8
    let old := Prior.withWrites src req fun _ ws _ _ _ _ => some ws
    let new := Wheel.withWrites src req fun _ ws _ _ _ _ => some ws
    let previousFile := if force then none else (Fit.beforeQualify src text).toOption.map Subtype.val
    let file := if force then none else (Fit.qualify src text).toOption.map Subtype.val
    unless (old.isSome == before && new.isSome == after && file.isSome == registered &&
        previousFile.isSome == (tag == "fitting RUNPATH")) do throw (IO.userError s!"admission mismatch on {tag}")
    if let some ws := new then
      let predicted := emit src ws
      if tag != "split differs" then unless predicted == out do throw (IO.userError s!"ordinary bytes on {tag}")
      unless (Dynamic.edit src req).toOption == some predicted do throw (IO.userError s!"raw bytes on {tag}")
    if let some promised := file then unless promised == out do throw (IO.userError s!"published bytes on {tag}")
    let trace := decision src req
    if tag == "growing RUNPATH" then
      unless trace.any (fun (clean,moves,again,oldPool,newPool) => clean > 0 && moves > 0 && again == some (1,true) && oldPool != newPool) do
        throw (IO.userError "growing SET did not settle its original detached span")
    if tag == "shared RUNPATH" then
      unless trace.any (fun (clean,moves,again,oldPool,newPool) => clean > 0 && moves > 0 && again == some (1,false) && oldPool != newPool) do
        throw (IO.userError "shared path did not demand another detached assignment")
    IO.println s!"{tag}: selected={trace}, raw {old.isSome}→{new.isSome}, published {previousFile.isSome}→{file.isSome}, {new.map List.length}"
