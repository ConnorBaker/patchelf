import ELFSage.Types.Symbol

def main (args : List String) : IO Unit := do
  let [path, name] := args | throw (IO.userError "expected FILE SYMBOL")
  let bytes ← IO.FS.readBinFile path
  let result := do
    let file ← mkRawELFFile? bytes
    file.getSymbolContents name
  match result with
  | .ok (addr, body) => IO.println s!"address={addr} size={body.size} first4={body.data.toList.take 4}"
  | .error e => throw (IO.userError e)
