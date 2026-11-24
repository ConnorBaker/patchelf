import Slot

private def required (key : String) : IO String := do
  let some x ← IO.getEnv key | throw (IO.userError s!"missing {key}")
  pure x

private def predict : IO Unit := do
  let src ← IO.FS.readBinFile (← required "FIT_ELF")
  let request ← required "FIT_PATH"
  match Fit.qualify src request with
  | .error msg => IO.println s!"refused {msg}"
  | .ok out =>
    IO.FS.writeBinFile (← required "FIT_RESULT") out.val
    IO.println "qualified"

#eval predict
