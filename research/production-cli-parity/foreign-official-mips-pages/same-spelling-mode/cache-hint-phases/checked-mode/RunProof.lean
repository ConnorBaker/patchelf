import ProofCase
def check : IO Unit := do
  let some files ← IO.getEnv "ELF_CASES" | throw (IO.userError "missing ELF_CASES")
  run (files.splitOn ":")
#eval check
