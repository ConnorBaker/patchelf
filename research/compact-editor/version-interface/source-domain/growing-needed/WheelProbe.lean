import WheelStage
open Editor Wheel
#eval show IO Unit from do
  let [input,old,new,dest] := (← IO.getEnv "WHEEL_CASE").get!.splitOn ":" | throw (IO.userError "expected four case fields")
  let src ← IO.FS.readBinFile input
  let some ws := second src old.toUTF8 new.toUTF8 | throw (IO.userError "second source certificate declined")
  let out := Header.emit src ws.val
  IO.println s!"{ws.val.length} writes; {src.size} to {out.size} bytes; {ws.val.map (fun (p,b) => (p,b.size))}"
  IO.FS.writeBinFile dest out
