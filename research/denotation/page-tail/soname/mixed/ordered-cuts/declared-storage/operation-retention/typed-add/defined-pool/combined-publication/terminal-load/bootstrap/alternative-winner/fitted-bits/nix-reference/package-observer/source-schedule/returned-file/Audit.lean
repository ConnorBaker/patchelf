import Lean
import Applied
open Lean Elab Command
run_elab do
  let env ← getEnv
  let ns := [`Applied,`TailResources,`Tail,`Payload,`Returned,`Delivery,`AcquireWindow]
  let ids ← ns.mapM fun n => (env.getModuleIdx? n).getDM (throwError "missing {n}")
  let mut seen := 0
  for (n,_) in env.constants.toList do
    if (env.getModuleIdxFor? n).any ids.contains then
      let extra := (← collectAxioms n).filter fun a => ![ ``propext,``Quot.sound,``Classical.choice].contains a
      unless extra.isEmpty do throwError "axiom on {n}: {extra}"
      seen := seen+1
  logInfo m!"{seen} declarations, standard axioms"
