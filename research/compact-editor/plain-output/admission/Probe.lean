import Editor.Copy
def main (files : List String) : IO Unit := do
  for f in files do
    let b ← IO.FS.readBinFile f
    let result := Editor.Header.check b >>= fun _ => Editor.Header.copyAdmission b
    match result with
    | .ok () => IO.println (f ++ " OK")
    | .error e => IO.println (f ++ " ERROR " ++ e)
