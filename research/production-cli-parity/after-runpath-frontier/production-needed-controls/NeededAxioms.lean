import Lean
import Patchelf.Elf.NeededReplacement
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for moduleName in [`Patchelf.Elf.StoredNeeded, `Patchelf.Elf.SectionNeeded, `Patchelf.Elf.NeededReplacement] do
    let some idx := env.getModuleIdx? moduleName | throwError "module missing"
    for (decl, _) in env.constants.toList do
      if env.getModuleIdxFor? decl == some idx then
        logInfo m!"OWNED {moduleName} {decl}"
        elabCommand (← `(#print axioms $(mkIdent decl)))
