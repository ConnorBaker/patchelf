import Slot
open Editor

def checkFitting (list : String) : IO Unit := do
  for line in (← IO.FS.readFile list).splitOn "\n" do
    let [label,src,target,dest] := line.splitOn "\t" | continue
    let bytes ← IO.FS.readBinFile src
    let qualified := Fit.qualify bytes target
    match qualified with
    | .error _ => IO.println s!"{label} source refused; executable success={dest != "-"}"
    | .ok result =>
      if dest == "-" then throw (IO.userError "source expected a refused file")
      unless result.val == (← IO.FS.readBinFile dest) do throw (IO.userError "fitting output differs")
      IO.println s!"{label} source and file agree"

