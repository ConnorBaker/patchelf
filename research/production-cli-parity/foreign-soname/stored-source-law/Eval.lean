import VerifySoname
def cases : IO Unit := do
  let some file ← IO.getEnv "SONAME_CASES" | throw (IO.userError "missing table")
  checkSonames (((← IO.FS.readFile file).splitOn "\n").filter (· != "") |>.map (·.splitOn "\t"))
#eval cases
