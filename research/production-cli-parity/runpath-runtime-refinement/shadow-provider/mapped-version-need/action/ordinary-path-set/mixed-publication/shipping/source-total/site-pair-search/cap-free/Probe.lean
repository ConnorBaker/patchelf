import Q
open Patchelf.Elf ClassView StoredNeeded NeededReplacement MappedRequirements
def main (args : List String) : IO Unit := do
  for file in args do
    let input ← IO.FS.readBinFile file
    let path := ((←IO.getEnv "MIXPATH").getD "$ORIGIN/a").toUTF8
    let names := [("libchoice.so".toUTF8,"VER_2".toUTF8)]
    let before ← IO.monoNanosNow
    let plan := do
      let some s ← elect input | throw "no elected source"
      mixedPathPlan input path names s
    match plan with
    | .error e => IO.println s!"{file} refuse {e} {(←IO.monoNanosNow)-before}"
    | .ok r =>
      IO.println s!"{file} chose {r.val.map (·.1.pos)} {(←IO.monoNanosNow)-before}"
      IO.FS.writeBinFile (file++".plan") (emit input r.val)
