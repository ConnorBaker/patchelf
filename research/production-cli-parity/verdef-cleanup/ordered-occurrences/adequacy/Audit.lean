import Caller
import Lean
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let some i := env.getModuleIdx? `Snapshot | throwError "absent"
  for (d, _) in env.constants.toList do
    if env.getModuleIdxFor? d == some i then
      logInfo m!"OWN Snapshot {d}"
      elabCommand (← `(#print axioms $(mkIdent d)))
run_cmd do
  let env ← getEnv
  let some i := env.getModuleIdx? `Equivalence | throwError "absent"
  for (d, _) in env.constants.toList do
    if env.getModuleIdxFor? d == some i then
      logInfo m!"OWN Equivalence {d}"
      elabCommand (← `(#print axioms $(mkIdent d)))
run_cmd do
  let env ← getEnv
  let some i := env.getModuleIdx? `Caller | throwError "absent"
  for (d, _) in env.constants.toList do
    if env.getModuleIdxFor? d == some i then
      logInfo m!"OWN Caller {d}"
      elabCommand (← `(#print axioms $(mkIdent d)))
