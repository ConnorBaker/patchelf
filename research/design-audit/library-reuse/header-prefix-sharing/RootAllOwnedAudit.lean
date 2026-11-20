import Lean
import HeaderSharing
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `HeaderSharing | throwError "audited module absent"
  for (decl, _) in env.constants.toList do
    if env.getModuleIdxFor? decl == some idx then
      logInfo m!"ROOT_OWNED {decl}"
      elabCommand (← `(#print axioms $(mkIdent decl)))
