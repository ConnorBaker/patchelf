import CallbackSource
open Editor Header CallbackSource

#eval show IO Unit from do
  let some path ← IO.getEnv "CALLBACK_INPUT" | throw (IO.userError "missing input")
  let b ← IO.FS.readBinFile path
  let .ok s := arrayAt (.source b) | throw (IO.userError "missing section")
  let .ok (legacy,pos,va,size) := loaderArray (.source b) | throw (IO.userError "missing loader array")
  IO.println s!"{s.file.pos} {s.va} {s.file.len} {pos} {va} {size} {legacy}"
