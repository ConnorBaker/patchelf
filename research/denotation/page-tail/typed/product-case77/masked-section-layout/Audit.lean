import Patchelf.Main
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let owners := #[`Patchelf.CLI.keepsPathSuffix,`Patchelf.CLI.moveOrdinaryPoolUsing,`Patchelf.CLI.placedPathPool,
    `Patchelf.CLI.separateOrdinaryPool,`Patchelf.CLI.movedPublication?]
  for root in owners do
    let mut count := 0
    for (name,_) in env.constants do
      if !root.isPrefixOf name then continue
      let xs ← collectAxioms name
      unless xs.all (fun x => #[`propext,`Quot.sound,`Classical.choice].contains x) do
        throwError m!"{name} uses extra axioms"
      count := count + 1
    unless count > 0 do throwError m!"missing {root}"
    logInfo m!"{root} {count}"
