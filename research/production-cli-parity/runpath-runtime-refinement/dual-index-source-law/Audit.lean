import Lean
import PathIndexReadback
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for mod in #[`Patchelf.Elf.PathIndexAssignments,`PathIndexReadback] do
    let some idx := env.getModuleIdx? mod | throwError "module absent"
    for (decl,_) in env.constants.toList do
      if env.getModuleIdxFor? decl == some idx then
        logInfo m!"OWNED {decl}"
        elabCommand (← `(#print axioms $(mkIdent decl)))
