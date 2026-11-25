import Source
open Editor Header DirectPrefix

#eval show IO Unit from do
  let some input ← IO.getEnv "PREFIX_INPUT" | throw (IO.userError "missing input")
  let some predicted ← IO.getEnv "PREFIX_PREDICTION" | throw (IO.userError "missing destination")
  let src ← IO.FS.readBinFile input
  if let some q := fromOriginal src then
    IO.FS.writeBinFile predicted (emit src q.writes)
    IO.println q.writes.length
  else IO.println "unavailable"
