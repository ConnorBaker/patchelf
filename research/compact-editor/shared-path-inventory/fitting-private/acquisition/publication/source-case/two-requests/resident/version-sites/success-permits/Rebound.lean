import SourceFile
open Editor Dynamic
#eval show IO Unit from do
  let some root ← IO.getEnv "PKG_LAW_INPUTS" | throw (IO.userError "missing PKG_LAW_INPUTS")
  for name in ["bfd","bfd-stripped","gold","gold-stripped"] do
    let src ← IO.FS.readBinFile (root ++ "/" ++ name ++ ".so")
    let expected ← IO.FS.readBinFile (root ++ "/" ++ name ++ ".out")
    let .ok actual := edit src (replaceNeeded [("source-data.so".toUTF8,"otherABI.so".toUTF8)]) | throw (IO.userError name)
    unless actual == expected do throw (IO.userError ("publication differs on " ++ name))
    IO.println (name ++ ": staged ordinary Dynamic.edit returned the prior complete file")
