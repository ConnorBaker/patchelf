import FileResult
def main (files : List String) : IO Unit := do
  for f in files do
    let src ← IO.FS.readBinFile f
    match RoleAppend.publication src "x".toUTF8 "/unused" f with
    | .ok ⟨out,_⟩ => IO.println out.size
    | .error e => IO.println e
