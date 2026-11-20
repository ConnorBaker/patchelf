import Lean
import CheckTables
import TableProjection
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for mod in [`CheckTables,`TableProjection] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    for (n,_) in env.constants.toList do
      if env.getModuleIdxFor? n == some idx then
        logInfo m!"OWNED {mod} {n}"
        elabCommand (← `(#print axioms $(mkIdent n)))
