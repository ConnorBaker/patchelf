import CallbackPublic
#eval show IO Unit from do
  let some top ← IO.getEnv "CASES" | throw <| IO.userError "missing corpus"
  for c in ← (System.FilePath.mk top).readDir do
    let d := c.path
    let src ← IO.FS.readBinFile (d/"original")
    let path ← IO.FS.readFile (d/"path")
    let force ← (d/"force").pathExists
    let page ← if ← (d/"page").pathExists then do
      let some p := CallbackPublic.Page.ofString? (← IO.FS.readFile (d/"page")) | throw <| IO.userError "page"
      pure p
    else pure CallbackPublic.Page.omitted
    if let some pub := CallbackPublic.qualify src "app" path force page then IO.FS.writeBinFile (d/"offer") pub.offer.out
    if (CallbackPublic.refusal src "app" path force page).isSome then IO.FS.writeFile (d/"refusal") ""
