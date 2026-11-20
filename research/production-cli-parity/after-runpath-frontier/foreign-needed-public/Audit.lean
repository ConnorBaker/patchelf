import Lean
import ForeignWitness
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let wanted := #[`ForeignWitness,`ForeignCommand,`ForeignIngress,`ForeignArgs,`NeededSourcePlan,`NeededDash,`Output]
  let ids ← wanted.mapM fun m => do
    let some i := env.getModuleIdx? m | throwError "missing {m}"
    return i
  for (decl, _) in env.constants.toList do
    if let some i := env.getModuleIdxFor? decl then
      if ids.contains i then
        let axioms ← collectAxioms decl
        for ax in axioms do
          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "unexpected {ax} in {decl}"
        logInfo m!"AUDITED {decl}"
