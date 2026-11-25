import Editor.Dynamic
import Batteries.Tactic.OpenPrivate
open Editor Header Dynamic
open private image prefixSpace PrefixSpace.writes PrefixSpace.fits PrefixSpace.retained from Editor.Dynamic

#eval show IO Unit from do
  let some file ← IO.getEnv "PREFIX_INPUT" | throw (IO.userError "missing input")
  let src ← IO.FS.readBinFile file
  match (do prefixSpace (← image src) src (flags1,nodeflib)) with
  | .error err => throw (IO.userError err)
  | .ok q =>
    if let some dst ← IO.getEnv "PREFIX_SCHEDULE" then IO.FS.writeBinFile dst (emit src (PrefixSpace.writes q))
    IO.println s!"{PrefixSpace.fits q} {PrefixSpace.retained q} {(PrefixSpace.writes q).length}"
