import Lean
import Bridge
open Lean Elab Command
run_elab do
  let env ← getEnv
  let modules := [`CleanPlan,`ReifiedStored,`EntryAcquire,`EntrySource,`Bridge]
  let indices ← modules.mapM fun n => env.getModuleIdx? n |>.getDM (throwError "missing {n}")
  let mut count := 0
  for (name,_) in env.constants.toList do
    if (env.getModuleIdxFor? name).any indices.contains then
      let axioms ← collectAxioms name
      let extra := axioms.filter fun n => ![``propext,``Classical.choice,``Quot.sound].contains n
      unless extra.isEmpty do throwError "unexpected axioms on {name}: {extra}"
      count := count+1
  logInfo m!"{count} declarations, standard axioms"
