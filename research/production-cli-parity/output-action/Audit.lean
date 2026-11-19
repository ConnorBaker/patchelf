import Lean
import Output
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Output | throwError "module missing"
  for (decl, _) in env.constants.toList do
    if env.getModuleIdxFor? decl == some idx then
      logInfo m!"OWNED {decl}"
      elabCommand (← `(#print axioms $(mkIdent decl)))
