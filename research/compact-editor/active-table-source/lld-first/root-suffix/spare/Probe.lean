import Predict
#eval show IO Unit from do
  let some f ← IO.getEnv "SPARE_SOURCE" | throw <| IO.userError "missing original"
  let some p ← IO.getEnv "SPARE_REQUEST" | throw <| IO.userError "missing path"
  Spare.probe [f,p]
