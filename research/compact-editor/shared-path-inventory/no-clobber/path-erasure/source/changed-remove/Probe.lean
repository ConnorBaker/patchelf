import RemoveFile
open Editor Header
#eval show IO Unit from do
  let some input ← IO.getEnv "REMOVE_ORIGINAL" | throw <| IO.userError "missing original"
  let some expected ← IO.getEnv "REMOVE_RESULT" | throw <| IO.userError "missing result"
  let src ← IO.FS.readBinFile input
  let some p := PathRemoval.construct src | throw <| IO.userError "outside constructed source domain"
  let out := emit src [(p.atOffset,p.bytes)]
  unless out == (← IO.FS.readBinFile expected) do throw <| IO.userError "different public file"
  IO.println s!"DYNAMIC window {p.atOffset}+{p.bytes.size}, retained pool {p.oldPool.file.pos}+{p.oldPool.file.len}"
