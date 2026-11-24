import WheelFile
open Editor Header Dynamic

#eval show IO Unit from do
  let args := (← IO.FS.readFile "argv").splitOn "\n"
  let [srcName,target,"--replace-needed",old,new,"--force-rpath","--set-rpath",path,file] := args
    | throw <| IO.userError "unexpected argv"
  unless Wheel.args file old new path == args.drop 2 do throw <| IO.userError "registered argv"
  let src ← IO.FS.readBinFile srcName
  let req := setSearchPath true path.toUTF8
  let writes := fun (ws : Writes) => ws.map fun (o,b) => (o,b.size)
  match nameAssignment src req false with
  | .error reason => IO.println s!"name assignment refused {reason}"
  | .ok _ => IO.println "name assignment accepted"
  let stage := Wheel.withNames src req fun same ws _ _ _ => some (same,ws)
  if let some (same,ws) := stage then IO.println s!"resident {same}, path writes {writes ws}"
  let some ⟨first,_,_⟩ := Wheel.first src file old new path | IO.println "first refused"; return
  let mid := emit src first
  let some ⟨second,_⟩ := Wheel.second mid old.toUTF8 new.toUTF8 | IO.println "second refused"; return
  let some p := Wheel.construct src file old new path | IO.println "file constructor refused"; return
  let predicted := emit (emit src p.firstWrites) p.secondWrites
  unless p.firstWrites == first && p.secondWrites == second do throw <| IO.userError "certificate stage mismatch"
  IO.FS.writeBinFile (target ++ ".mid") mid
  IO.FS.writeBinFile target predicted
  IO.println s!"published {writes p.firstWrites} {writes p.secondWrites} {predicted.size}"
