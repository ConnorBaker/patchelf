import Lean
import RegisteredSet
import WholeName
open Lean Elab Command
run_elab do
  let env ← getEnv
  let modules := [`LinkedOccurrence,`OccurrenceAt,`EnrolledName,`WholeName,`LinkedDelivery,`RegisteredSet,`Applied]
  let ids ← modules.mapM fun n => (env.getModuleIdx? n).getDM (throwError "missing {n}")
  let mut count := 0
  for (n,_) in env.constants.toList do
    if (env.getModuleIdxFor? n).any ids.contains then
      let extra := (← collectAxioms n).filter fun a => ![ ``propext,``Quot.sound,``Classical.choice].contains a
      unless extra.isEmpty do throwError "axiom on {n}: {extra}"
      count := count+1
  logInfo m!"{count} declarations, standard axioms"
