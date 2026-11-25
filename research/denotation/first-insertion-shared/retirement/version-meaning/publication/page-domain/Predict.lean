import CallbackPublic

#eval show IO Unit from do
  let some root ← IO.getEnv "CASES" | throw <| IO.userError "missing corpus"
  for entry in ← (System.FilePath.mk root).readDir do
    let d := entry.path
    let explicit ← if ← (d/"page").pathExists then do
      let word ← IO.FS.readFile (d/"page")
      let some p := CallbackPublic.Page.ofString? word | throw <| IO.userError word
      pure p
    else pure CallbackPublic.Page.omitted
    let source ← IO.FS.readBinFile (d/"input")
    let path ← IO.FS.readFile (d/"path")
    if let some witness := CallbackPublic.qualify source "app" path (← (d/"force").pathExists) explicit then
      IO.FS.writeBinFile (d/"offer") witness.offer.out
    if (CallbackPublic.refusal source "app" path (← (d/"force").pathExists) explicit).isSome then
      IO.FS.writeFile (d/"refusal") ""
    let size := match explicit with | .omitted => none | .given _ n _ => some n
    let tag := if ← (d/"force").pathExists then 15 else 29
    let name := path.toUTF8
    let inner := (CallbackSource.fromOriginal source name tag "exported_api".toUTF8 size).isSome
    let prior := (Prior.fromOriginal source name tag size).isSome
    let version := (VersionObservation.observe source "exported_api".toUTF8).toOption.isSome
    IO.FS.writeFile (d/"readers") s!"{inner} {prior} {version}"
