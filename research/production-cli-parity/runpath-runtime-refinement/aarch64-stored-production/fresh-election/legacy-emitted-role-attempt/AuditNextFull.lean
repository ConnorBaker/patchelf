import ActualEncodedHeader
import HeaderCodecProbe
import ActualEncodedSection
import ActualEncodedPHT
import ProgramCodecBridge
import ReadWindowProbe
import BackingProbe
import Lean
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for moduleName in #[`ActualEncodedHeader,`HeaderCodecProbe,`ActualEncodedSection,`ActualEncodedPHT,`ClassScalarRead,`ProgramCodecBridge,`ReadWindowProbe,`BackingProbe] do
    let some module := env.getModuleIdx? moduleName | throwError "missing module"
    let mut count := 0
    for (name, _) in env.constants.toList do
      if env.getModuleIdxFor? name == some module then
        let axioms ← collectAxioms name
        unless axioms.all (fun a => #[`propext, `Classical.choice, `Quot.sound].contains a) do
          throwError "unexpected axioms {name}: {axioms}"
        logInfo m!"{name}: {axioms}"
        count := count + 1
    logInfo m!"all-owned {moduleName}: {count}"
