import PlainSource
def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "fixture directory")
  let src ← IO.FS.readBinFile (dir++"/cached-consumer.so")
  let known ← IO.FS.readBinFile (dir++"/forced.so")
  let some r := PlainForce.original src ".".toUTF8 | throw (IO.userError "original conditions refused")
  unless r.1 == known do throw (IO.userError "result differs")
  IO.println s!"original conditions admitted; literal flagPathResult equals checked native {known.size}-byte result"
