import Trial
import Stream
open Patchelf Elf CLI
def firstError (_ : DynEntry) : Except CliError Bool := .error (.badArgs "first")
def main (argv : List String) : IO Unit := do
  let [path] := argv | throw (IO.userError "fixture")
  let src ← IO.FS.readBinFile path
  let pe ← IO.ofExcept ((parse src).mapError reprStr)
  let some ix := pe.elf.dynamicIdx | throw (IO.userError "no dynamic")
  for n in [100,100000,500000] do
    let rows := (Array.replicate n ({tag := .needed,value := 1} : DynEntry)).push ⟨.null,9⟩
    let elf := pe.elf.updateSectionContent ix (.dynamic rows)
    for (name,call) in [("old",CLI.compactDynamicRows),("eager",CompactionTrial.compactDynamicRows),
        ("stream",StreamingTrial.compactDynamicRows),("eager",CompactionTrial.compactDynamicRows),("old",CLI.compactDynamicRows)] do
      let start ← IO.monoNanosNow
      let .error (.badArgs "first") := call src elf firstError | throw (IO.userError "changed result")
      IO.println s!"{n} {name} {(← IO.monoNanosNow)-start}"
