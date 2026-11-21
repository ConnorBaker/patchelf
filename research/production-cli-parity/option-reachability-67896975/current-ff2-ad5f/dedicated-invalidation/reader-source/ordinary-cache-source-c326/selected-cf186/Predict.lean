import OrdinaryCacheSource

def main (args : List String) : IO Unit := do
  let [source, output] := args | throw (IO.userError "expected source and prediction path")
  let raw ← IO.FS.readBinFile source
  match CacheRemoval.ordinaryCacheSource raw with
  | .error why => IO.println ("declined " ++ why)
  | .ok proof =>
    IO.FS.writeBinFile output proof.final
    IO.println "accepted"
