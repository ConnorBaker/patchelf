import Bench
def timed : IO Unit := do
  let some paths ← IO.getEnv "MODE_BENCH_FILES" | throw (IO.userError "missing inputs")
  bench (paths.splitOn ":")
#eval timed
