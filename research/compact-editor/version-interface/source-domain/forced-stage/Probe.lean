import WheelFile
open Editor
def checkWheel (root : String) : IO Unit := do
  let text := (← IO.FS.readFile (root++"/args")).splitOn "\n"
  let ["--replace-needed",old,new,"--force-rpath","--set-rpath",path,file,""] := text
    | throw <| IO.userError s!"unexpected args {text}"
  let src ← IO.FS.readBinFile (root++"/original.so")
  let mid ← IO.FS.readBinFile (root++"/mid.so")
  let some result := Wheel.construct src file old new path | throw <| IO.userError "source refused"
  let out ← IO.FS.readBinFile (root++"/seq.so")
  unless Header.emit mid result.secondWrites == out do throw <| IO.userError "changed final file"
  unless Header.emit src result.firstWrites == mid do throw <| IO.userError "changed first-stage file"
  unless (Wheel.construct mid file old new path).isNone do throw <| IO.userError "unexpected historical RPATH acceptance"
  unless (Wheel.construct src file old new (String.ofList (List.replicate 512 'x'))).isNone do
    throw <| IO.userError "unexpected growing first-stage acceptance"
  IO.println s!"{root}: {result.firstWrites.length}+{result.secondWrites.length}"
