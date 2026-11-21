import GroupedConstruction
open I386Construction
def trial : IO Unit := do
  let some path ← IO.getEnv "ADMISSION_SOURCE" | throw (IO.userError "missing source")
  let src ← IO.FS.readBinFile path
  for text in ["x".pushn 'x' 2684,"x".pushn 'x' 2685] do
    match mainCommand src text false false with
    | .ok x => IO.println s!"{text.utf8ByteSize}: ok {x.val.size}"
    | .error e => IO.println s!"{text.utf8ByteSize}: {e}"
#eval trial
