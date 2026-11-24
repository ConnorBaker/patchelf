import Source
open Editor
#eval show IO Unit from do
  let some src ← IO.getEnv "INDEX_SOURCE" | throw (IO.userError "source")
  let some out ← IO.getEnv "INDEX_OUTPUT" | throw (IO.userError "output")
  let b ← IO.FS.readBinFile src
  IO.println s!"prior prediction: {(Resident.sourceFile b "libold.so" "libanswer.so").isSome}"
  match OrderedNames.file b "libold.so" "libanswer.so" with
  | some result =>
    unless Header.emit b result.val == (← IO.FS.readBinFile out) do throw (IO.userError "prediction differs")
    IO.println s!"{result.val.map fun w => (w.1,w.2.data.toList)}"
  | none => IO.println "unavailable"
