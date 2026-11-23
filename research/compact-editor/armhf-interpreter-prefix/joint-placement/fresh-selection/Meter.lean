import Exact
open Editor

def main (args : List String) : IO Unit := do
  let [file,txt] := args | throw (IO.userError "input and literal")
  let src ← IO.FS.readBinFile file
  let path := txt.toUTF8
  for _ in [:6] do
    let start ← IO.monoNanosNow
    let .ok out := Interpreter.set src path (some 4096) | throw (IO.userError "setter refused")
    let mid ← IO.monoNanosNow
    let .ok g := WindowFile.source src path (some 4096) | throw (IO.userError "resources declined")
    let forced := WindowFile.noEarlier src path g.s g.ps g.r
    let stop ← IO.monoNanosNow
    IO.println s!"{out.size} {forced} {mid-start} {stop-mid}"
