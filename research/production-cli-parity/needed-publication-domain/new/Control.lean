import SelectedPublic
open VersionWord.Joint
def report (f : String) : IO Unit := do
  let src ← IO.FS.readBinFile f
  match qualifyPublication src with
  | .ok _ => IO.println s!"{f}: admitted"
  | .error e => IO.println s!"{f}: {e}"
#eval report "../count-one"
#eval report "../absent"
#eval report "../slack-5a0"
#eval report "../verneed-pointer"
#eval report "../versym-pointer"
