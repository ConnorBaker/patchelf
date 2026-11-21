import Stored

def main (args : List String) : IO Unit := do
  let [kind,input,output] := args | throw (IO.userError "expected case, input, output")
  let src ← IO.FS.readBinFile input
  let out ← IO.FS.readBinFile output
  match PackageRpath.Stored.construct src "$ORIGIN".toUTF8 with
  | .ok result =>
    unless kind == "control" && result.val == out do throw (IO.userError "unexpected stored-index success")
    IO.println "stored-index constructor accepted"
  | .error why =>
    unless kind != "control" && why == "linked and runtime names differ" do throw (IO.userError why)
    IO.println why
