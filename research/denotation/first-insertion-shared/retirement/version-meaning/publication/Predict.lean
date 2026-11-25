import CallbackSource

#eval show IO Unit from do
  let some source ← IO.getEnv "CALLBACK_INPUT" | throw (IO.userError "missing input")
  let some request ← IO.getEnv "CALLBACK_PATH" | throw (IO.userError "missing requested bytes")
  let some dest ← IO.getEnv "CALLBACK_OUT" | throw (IO.userError "missing destination")
  let src ← IO.FS.readBinFile source
  let path ← IO.FS.readBinFile request
  if let some q := CallbackSource.fromOriginal src path then
    IO.FS.writeBinFile dest q.out
    IO.println s!"{q.layout.page} {q.layout.stop} {q.layout.next} {q.layout.arr} {q.layout.len} {q.layout.va} {q.layout.legacy}"
  else IO.println "unavailable"
