import Editor.Dynamic
import Lean.Elab.Command
run_elab do
  for n in (← Lean.getEnv).allImportedModuleNames do
    Lean.logInfo m!"{n}"
