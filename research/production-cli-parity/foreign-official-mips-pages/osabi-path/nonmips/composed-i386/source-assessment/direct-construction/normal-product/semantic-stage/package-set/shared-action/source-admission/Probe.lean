import GroupedConstruction
open I386Construction
def trial : IO Unit := do
  let some path ← IO.getEnv "ADMISSION_SOURCE" | throw (IO.userError "missing source")
  let src ← IO.FS.readBinFile path
  for text in ["","a","b","/a","/b","/a\x00","x".pushn 'x' 1023,"x".pushn 'x' 4095,"x".pushn 'x' 8191] do
    match mainCommand src text false false with
    | .ok x => IO.println s!"{text.utf8ByteSize}: ok {x.val.size}"
    | .error e => IO.println s!"{text.utf8ByteSize}: {e}"
#eval trial
