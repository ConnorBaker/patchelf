import D18FittingRun
import Lean
open Lean in
run_cmd do
  let env ← getEnv
  for name in [`Patchelf.Research.FittingCommand.directRun,`Patchelf.Research.FittingCommand.direct,
    `Patchelf.Research.FittingCommand.DirectRuns,`Patchelf.Research.FittingCommand.Public,
    `DirectParser.checkOriginal,`DirectParser.Coordinates.validated,
    `Patchelf.Research.FittingSlot.originalValidation,`Patchelf.Research.FittingSlot.OriginalValidation,
    `Patchelf.Research.FittingSlot.fact,`Patchelf.Research.FittingSlot.pick] do
    let some ci := env.find? name | throwError "missing {name}"
    IO.println s!"{name} type={hash ci.type}"
    if let some val := ci.value? then IO.println s!"{name} value={hash val} refs={repr ((val.getUsedConstants.map toString).qsort (· < ·))}"

open Lean in
run_cmd do
  let env ← getEnv
  for (n,ci) in env.constants.toList do
    if n.toString.startsWith "Patchelf.Research.FittingSlot.instDecidableEqStringTable_" then
      if let some val := ci.value? then IO.println s!"INSTANCE {n} {hash ci.type} {hash val} refs={repr val.getUsedConstants}"
