import SourceFile
open Editor Header Dynamic FileReading
open private Image.pool from Editor.Dynamic
#eval show IO Unit from do
  let some file ← IO.getEnv "PLAN_ELF" | throw (IO.userError "file")
  let some name ← IO.getEnv "PLAN_NAME" | throw (IO.userError "replacement")
  let b ← IO.FS.readBinFile file
  let r := replaceNeeded [("libfirst.so".toUTF8,name.toUTF8)]
  let .ok a := nameAssignment b r false | throw (IO.userError "no original plan")
  let actual := (edit b r).toOption
  let ws := (OrderedNames.file b "libfirst.so" name).map Subtype.val
  IO.println (b.size,(Image.pool a.v).size,a.pool.size,actual.map ByteArray.size,ws.map List.length,
    ws.any (fun w => actual == some (emit b w)))
