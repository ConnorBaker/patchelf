import Lean
import TypedDynamicStage
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for mod in #[`TypedDynamic, `NativeWord64, `TypedDynamicStage] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    for (decl, _) in env.constants.toList do
      if env.getModuleIdxFor? decl == some idx then
        logInfo m!"OWNED {mod} {decl}"
        elabCommand (← `(#print axioms $(mkIdent decl)))
