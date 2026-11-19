import DirectBoundary
open ElfDenotation Growth

def main (args : List String) : IO Unit := do
  let [input] := args | throw (IO.userError "INPUT")
  let source := Buffer.ofByteArray (← IO.FS.readBinFile input)
  match DirectBoundary.readBoundary source with
  | .error error => IO.println s!"Boundary rejects: {error}"
  | .ok _ => throw (IO.userError "Boundary unexpectedly accepts")
