import SourceFile
open Editor
#eval show IO Unit from do
  let [file,old,new,dest] := (← IO.getEnv "RESIDENT_CASE").get!.splitOn ":" | throw (IO.userError "expected 4 fields")
  let src ← IO.FS.readBinFile file
  match Resident.certifiedWrites src old new with
  | none => IO.println "declined"
  | some w => IO.println s!"{w.val.map fun (p,b) => (p,b.data.toList)}"; IO.FS.writeBinFile dest (Header.emit src w.val)
