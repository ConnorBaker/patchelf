import OriginalCommand
#eval show IO Unit from do
  for file in ((← IO.getEnv "CASES").getD "").splitOn "," do
    let src ← IO.FS.readBinFile file
    for operand in ["VER_2","a"] do
      match MixedStorage.fromOriginal src operand.toUTF8 with
      | .ok _ => IO.println s!"{file}/{operand}: qualified"
      | .error reason => IO.println s!"{file}/{operand}: {reason}"
