import Reader
import Patchelf.Elf.PathVersionNeeds
open Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  let run := args[0]!
  let path := args[1]!
  let src ← IO.FS.readBinFile path
  for optimized in [false,true,true,false] do
    let start ← IO.monoMsNow
    let read := if optimized then sharedPathNameSource src else pathNameSource src
    let elapsed ← IO.monoMsNow
    let .ok (some s) := read | throw (IO.userError "original failed")
    let dimensions := s.worlds.map fun w => (w.1,w.2.map fun r => r.symbols.map Array.size)
    let answer := if run == "imports" then (do PathVersionNeeds.importsAt src s (← PathVersionNeeds.atSource src s)) else .ok []
    let .ok imports := answer | throw (IO.userError "imports failed")
    let endTime ← IO.monoMsNow
    IO.println s!"{optimized} {elapsed-start} {endTime-start} {reprStr dimensions} {imports.map (fun w => w.2.map Array.size)}"
