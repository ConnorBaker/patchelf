import Lean
open Lean
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [mod] := args | throw (IO.userError "expected module")
  let env ← importModules #[{module := mod.toName}] {}
  for name in env.allImportedModuleNames do
    IO.println name
