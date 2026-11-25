import CallbackPublic

#eval show IO Unit from do
  let some folder ← IO.getEnv "CALLBACK_PUBLIC_CASES" | throw (IO.userError "missing case directory")
  for case in ← System.FilePath.readDir folder do
    let src ← IO.FS.readBinFile (case.path / "input")
    let path ← IO.FS.readFile (case.path / "request")
    let symbol ← IO.FS.readBinFile (case.path / "symbol")
    if let some p := CallbackPublic.qualify src "package" path symbol then
      IO.FS.writeBinFile (case.path / "offer") p.offer.out
      for (label,bytes) in [("source-export",src),("published-export",p.offer.out)] do
        let .ok (sym,version,hash,value) := VersionObservation.observe bytes symbol | throw (IO.userError "export vanished")
        IO.FS.writeFile (case.path / label) s!"{String.fromUTF8! sym} {String.fromUTF8! version} {hash} {value}"
    if (CallbackPublic.refusal src "package" path).isSome then
      IO.FS.writeFile (case.path / "refusal") ""
