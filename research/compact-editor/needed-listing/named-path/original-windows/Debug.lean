import Named
#eval show IO Unit from do
  let root ← IO.getEnv "DEBUG_CASE"
  let src ← IO.FS.readBinFile root.get!
  unless (Fit.Named.project src []).isNone do throw (IO.userError "a missing path record was synthesized")
  IO.println "debug companion has no qualified path input"
