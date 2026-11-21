import Lean
import ExistingTrace
import PayloadCase

open Lean Elab Command
run_cmd do
  let env ← getEnv
  for name in [`OSPathFrame, `PayloadOn, `FittedPayload, `PayloadCase, `ExistingTrace] do
    let some idx := env.getModuleIdx? name | throwError "missing module {name}"
    for (decl, _) in env.constants.toList do
      if env.getModuleIdxFor? decl == some idx then
        logInfo m!"Owned {name} {decl}"
        elabCommand (← `(#print axioms $(mkIdent decl)))
