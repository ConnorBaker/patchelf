import PreviousStop
open Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  let [mode,input,output] := args | throw <| IO.userError "mode input output"
  let src ← IO.FS.readBinFile input
  let start ← IO.monoNanosNow
  let result := if mode == "previous" then RuntimePathStop.scannedRemoval src else RuntimePathStop.remove src
  match result with
  | .error e => throw <| IO.userError e
  | .ok out =>
    let duration := (← IO.monoNanosNow) - start
    IO.FS.writeBinFile output out
    IO.println duration
