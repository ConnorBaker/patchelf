import Lean
import Patchelf.Elf.MappedRequirements
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for mod in #[`Patchelf.Elf.MappedDefinitions, `Patchelf.Elf.VersionReference, `Patchelf.Elf.MappedRequirements] do
    let some idx := env.getModuleIdx? mod | throwError "missing module"
    for (decl, _) in env.constants.toList do
      if env.getModuleIdxFor? decl == some idx then
        logInfo m!"OWNED {decl}"
        elabCommand (← `(#print axioms $(mkIdent decl)))
