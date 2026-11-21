module
import all Patchelf.Main
meta import Patchelf.Main
import all Patchelf.CLI.Flags
meta import Patchelf.CLI.Flags
private meta def exercise : IO Unit := do
  let some args ← IO.getEnv "I386_MAIN_ARGS" | throw (IO.userError "missing args")
  let rc ← main (args.splitOn "\n")
  IO.println s!"I386_MAIN_EXIT={rc}"
#eval exercise
