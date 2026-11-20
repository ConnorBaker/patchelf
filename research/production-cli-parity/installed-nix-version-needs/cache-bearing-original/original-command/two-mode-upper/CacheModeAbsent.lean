import CacheModeQualified
open CacheFitImage.TwoMode
def main (argv : List String) : IO Unit := do
  let [file,request] := argv | throw (IO.userError "expected file request")
  let src ← IO.FS.readBinFile file
  let text ← IO.FS.readBinFile request
  let some literal := String.fromUTF8? text | throw (IO.userError "invalid fixture operand")
  for force in [true,false] do
    match originalSet force src literal "output" file with
    | .ok _ => throw (IO.userError "cache-free source unexpectedly qualified")
    | .error msg => IO.println s!"force={force} {msg}"
