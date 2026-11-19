import Lean
import RetainedAtResult
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for name in [`FinalClass, `RetainedAtResult] do
    let some idx := env.getModuleIdx? name | throwError "missing theorem module"
    for (decl, _) in env.constants.toList do
      if env.getModuleIdxFor? decl == some idx then
        logInfo m!"OWNED {name} {decl}"
        elabCommand (← `(#print axioms $(mkIdent decl)))
