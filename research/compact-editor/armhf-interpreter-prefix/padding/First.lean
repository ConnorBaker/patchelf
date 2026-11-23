import Padding

def main (args : List String) : IO Unit := do
  let [file,path,mode,ordinary] := args | throw (IO.userError "source path qualification ordinary")
  let src ← IO.FS.readBinFile file
  match WindowFile.fromPadding src path.toUTF8 with
  | .error e =>
    unless mode == "refused" do throw (IO.userError e)
    IO.println s!"refused: {e}"
  | .ok value =>
    unless mode == "certified" do throw (IO.userError "unexpected source qualification")
    let mid := Editor.Header.emit src value.writes
    unless mid == (← IO.FS.readBinFile ordinary) do throw (IO.userError "different public setter")
    IO.println s!"assigned {value.writes.map fun (p,b) => (p,b.size)}"
