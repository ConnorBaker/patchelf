import DirectBoundary
open ElfDenotation Growth
def main (paths : List String) : IO Unit := do
  for path in paths do
    let b := Buffer.ofByteArray (← IO.FS.readBinFile path)
    let reader : List (String × Except String Unit) := [("shared", (SharedDocument.decode b).map fun _ => ()),
      ("hash", (SelectedHash.observe b).map fun _ => ()),("boundary",(DirectBoundary.readBoundary b).map fun _ => ())]
    for (name, result) in reader do
      match result with
      | .ok _ => IO.println s!"{path} {name} ok"
      | .error reason => IO.println s!"{path} {name} error {reason}"
