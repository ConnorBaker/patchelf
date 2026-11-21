import OriginalCommand
#eval show IO Unit from do
  let args := ((← IO.getEnv "CASES").get!).splitOn ","
  for file in args do
    let src ← IO.FS.readBinFile file
    match MixedStorage.fromOriginal src with
    | .ok _ => IO.println s!"{file}: dispatch and publication derived"
    | .error e => IO.println s!"{file}: {e}"
