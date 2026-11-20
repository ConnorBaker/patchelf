import ValidatorComparison
import Lean
open Lean in
run_cmd do
  let env ← getEnv
  for n in [`Patchelf.Research.FittingCommand.previousDirect,
    `DirectParser.previousCheckOriginal,`Patchelf.Research.FittingCommand.previousRun] do
    let some ci := env.find? n | throwError "missing {n}"
    let some e := ci.value? | throwError "missing body {n}"
    IO.println s!"{n} {repr ((e.getUsedConstants.map toString).qsort (· < ·))}"
