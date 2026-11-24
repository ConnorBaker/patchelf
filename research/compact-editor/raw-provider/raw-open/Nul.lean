import Editor.SearchPath

def main : IO Unit := do
  for p in [ByteArray.mk #[47,0,65], ByteArray.mk #[47,0,255]] do
    let result ← (Editor.SearchPath.provider .empty p).toBaseIO
    match result with
    | .error (.userError "NUL in provider path") => pure ()
    | _ => throw (IO.userError s!"unexpected provider result: {result}")
