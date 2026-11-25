import Equivalence

private def compareFiles : IO Unit := do
  let some paths ← IO.getEnv "EXPORT_INPUTS" | throw (IO.userError "no inputs")
  for file in paths.splitOn ":" do
    let b ← IO.FS.readBinFile file
    for name in ["exported_api","portable_package_api"] do
      let old := FirstPathDefinition.observe b name.toUTF8
      let new := VersionedExport.observe b name.toUTF8
      match old, new with
      | .ok x, .ok y => unless x == y do throw (IO.userError file)
      | .error x, .error y => unless x == y do throw (IO.userError file)
      | _, _ => throw (IO.userError file)
#eval compareFiles
