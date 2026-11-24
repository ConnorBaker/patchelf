import SourceFile
#eval show IO Unit from do
  let root ← IO.getEnv "PKG_LAW_INPUTS"
  for name in ["bfd","bfd-stripped","gold","gold-stripped"] do
    let src ← IO.FS.readBinFile (root.get! ++ "/" ++ name ++ ".so")
    let actual ← IO.FS.readBinFile (root.get! ++ "/" ++ name ++ ".out")
    let some plan := Resident.certifiedWrites src "source-data.so" "otherABI.so" | throw <| IO.userError name
    unless plan.val.length == 2 && Editor.Header.emit src plan.val == actual do throw <| IO.userError name
    IO.println s!"{name}: certified bytes equal ordinary output, write sizes {plan.val.map (·.2.size)}"
