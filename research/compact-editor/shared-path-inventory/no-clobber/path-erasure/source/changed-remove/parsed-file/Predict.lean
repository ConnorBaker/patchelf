import RemoveFile
open Editor Header

#eval show IO Unit from do
  let src ← IO.FS.readBinFile (← IO.getEnv "REMOVE_ORIGINAL").get!
  let some ⟨p, _⟩ := PathRemoval.fromOriginal src | throw <| IO.userError "outside constructed source domain"
  IO.FS.writeBinFile "predicted" (emit src [(p.atOffset,p.bytes)])
  IO.println s!"DYNAMIC {p.atOffset}+{p.bytes.size}, retained pool {p.oldPool.file.pos}+{p.oldPool.file.len}"
