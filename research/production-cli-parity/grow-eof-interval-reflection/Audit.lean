import Lean
import Patchelf.Elf.GrowEOF
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Patchelf.Elf.GrowEOF | throwError "missing module"
  for (decl, _) in env.constants.toList do
    if env.getModuleIdxFor? decl == some idx then
      logInfo m!"OWNED {decl}"
      elabCommand (← `(#print axioms $(mkIdent decl)))
