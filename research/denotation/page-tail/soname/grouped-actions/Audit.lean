import StepTrace
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for n in env.constants.toList.map Prod.fst do
    if n.toString.contains "StepTrace." then
      let xs ← collectAxioms n
      unless xs.all (fun x => #[`propext,`Quot.sound,`Classical.choice].contains x) do
        throwError m!"{n} uses extra axioms"
      logInfo m!"{n}: {xs}"
