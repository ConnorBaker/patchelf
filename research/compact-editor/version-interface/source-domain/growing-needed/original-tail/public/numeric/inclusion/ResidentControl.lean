import PublicCarry
open Editor Header
#eval show IO Unit from do
  let dir := (← IO.getEnv "GROWTH_CASES").get! ++ "/default-fresh"
  let src ← IO.FS.readBinFile (dir ++ "/original.so")
  let path ← IO.FS.readFile (dir ++ "/path")
  let old := "librelocanswer.so.1"
  let new := "relocanswer.so.1"
  unless (Wheel.fromSource src "engine.so" old new path).isNone do throw (IO.userError "expected growing-only refusal")
  let some p := Wheel.construct src "engine.so" old new path | throw (IO.userError "registered resident refusal")
  unless p.firstWrites.length == 2 && p.secondWrites.length == 2 do throw (IO.userError "unexpected resident assignments")
  IO.FS.writeBinFile (← IO.getEnv "RESIDENT_RESULT").get! (emit (emit src p.firstWrites) p.secondWrites)
#print axioms Wheel.carriesFile
