import Source

#eval show IO Unit from do
  let some file ← IO.getEnv "JOINT_SOURCE" | throw (IO.userError "missing source")
  let some dest ← IO.getEnv "JOINT_PREDICTED" | throw (IO.userError "missing destination")
  let src ← IO.FS.readBinFile file
  for force in [false,true] do
    if let some offer := DirectJointSource.fromOriginal src "$ORIGIN/private".toUTF8 none force then
      IO.FS.writeBinFile (dest ++ (if force then ".rpath" else ".runpath")) offer.out
