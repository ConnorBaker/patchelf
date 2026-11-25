import CallbackPublic

open BoundedRoot

private def text : Reading → String
  | .absent => "<absent>"
  | .missingBound => "<missing bound>"
  | .name b => String.fromUTF8Lossy b

#eval show IO Unit from do
  let some dir ← IO.getEnv "CALLBACK_ROLE_CASES" | throw (IO.userError "missing role cases")
  for c in ← System.FilePath.readDir dir do
    let src ← IO.FS.readBinFile (c.path / "source")
    let name ← IO.FS.readFile (c.path / "path")
    let force := ← (c.path / "force").pathExists
    let explicit := ← (c.path / "explicit").pathExists
    if let some p := CallbackPublic.qualify src "app" name force explicit then
      IO.FS.writeBinFile (c.path / "offer") p.offer.out
      let root ← IO.ofExcept (original src)
      let names ← [15,29].mapM fun t => text <$> IO.ofExcept (read (.source p.offer.out) root t)
      IO.FS.writeFile (c.path / "roots") (String.intercalate "\n" names)
    if (CallbackPublic.refusal src "app" name force explicit).isSome then
      IO.FS.writeFile (c.path / "refusal") ""
