import Export

def main (args : List String) : IO Unit := do
  let symbol :: files := args | throw (IO.userError "expected a symbol and files")
  for file in files do
    let contents ← IO.FS.readBinFile file
    match VersionedExport.observe contents symbol.toUTF8 with
    | .error e => IO.println s!"{file}\terror\t{e}"
    | .ok (name,version,hash,value) =>
      IO.println s!"{file}\tok\t{String.fromUTF8! name}\t{String.fromUTF8! version}\t{hash}\t{value}"
