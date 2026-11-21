import Patchelf.Main
#eval show IO Unit from do
  let some text ← IO.getEnv "NORMAL_ADD_ARGUMENTS" | throw (IO.userError "missing arguments")
  let code ← _root_.main (text.splitOn "\n")
  if code != 0 then throw (IO.userError s!"Main returned {code}")
