import Lean
open Lean
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  for arg in args do
    let env ← importModules #[{module := arg.toName}] {}
    IO.FS.writeFile (arg ++ ".imports") (String.intercalate "\n" (env.header.moduleNames.toList.map toString))
