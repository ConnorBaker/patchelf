import SonameFile
open Editor in
#eval show IO Unit from do
  let some root ← IO.getEnv "CONTROLS" | throw (IO.userError "test directory required")
  for (mode, name) in [("mirror","libanswer.so"),("dynamic","libanswer.so"),("version","libanswer.so"),
      ("all","libanswer.so"),("fixed","libanswer.so"),("agrees","libanswer.so"),("disagrees","libanswer.so"),
      ("etype","libanswer.so"),("nix","zlibVersion"),("conda","ZSTD_versionString")] do
    let src ← IO.FS.readBinFile (root ++ "/" ++ mode ++ "/original.so")
    let out ← IO.FS.readBinFile (root ++ "/" ++ mode ++ "/actual.so")
    let value := OrderedNames.sonameFile src name
    let proposed := Wheel.withNames src (OrderedNames.setName name.toUTF8) fun _ _ _ _ _ => some ()
    if let some v := value then
      unless (Header.emit src v.val.1) == out do throw (IO.userError mode)
    IO.println s!"{mode} names={proposed.isSome} certificate={value.isSome} writes={value.map (·.val.1.length)}"
