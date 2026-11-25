import JointSource

#eval show IO Unit from do
  let some sources ← IO.getEnv "JOINT_INPUTS" | throw (IO.userError "missing original files")
  let some outputs ← IO.getEnv "JOINT_OUTPUTS" | throw (IO.userError "missing output directory")
  for entry in ← System.FilePath.readDir sources do
    let src ← IO.FS.readBinFile entry.path
    for force in [false,true] do
      let role := if force then "rpath" else "runpath"
      if let some q := JointSource.fromOriginal src "$ORIGIN/private".toUTF8 none force then
        IO.FS.writeBinFile (System.FilePath.mk outputs / (entry.fileName ++ "-" ++ role)) q.out
