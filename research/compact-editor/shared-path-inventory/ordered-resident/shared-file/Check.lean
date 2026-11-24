import SourceFile
open Editor in
#eval show IO Unit from do
  let some root ← IO.getEnv "CONTROLS" | throw (IO.userError "controls directory required")
  for mode in ["mirror","dynamic","version","all","fixed"] do
    let path := root ++ "/" ++ mode
    let src ← IO.FS.readBinFile (path ++ "/original.so")
    let dst ← IO.FS.readBinFile (path ++ "/actual.so")
    let narrow := Resident.certifiedWrites src "libold.so" "libanswer.so"
    let general := OrderedNames.file src "libold.so" "libanswer.so"
    unless narrow.isSome == (mode == "mirror") && general.isSome == (mode != "fixed") do
      throw (IO.userError ("unexpected domain for " ++ mode))
    for ws in [narrow.map Subtype.val,general.map Subtype.val] do
      if let some writes := ws then
        unless Header.emit src writes == dst do throw (IO.userError ("published bytes differ for " ++ mode))
    IO.println s!"{mode} {narrow.isSome} {general.isSome} {(general.map (·.val.length))}"
