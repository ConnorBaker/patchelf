import Lean
open Lean
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  for arg in args do
    let e ← importModules #[{module := arg.toName}] {}
    IO.FS.writeFile (arg ++ ".imports") (String.intercalate "\n" (e.header.moduleNames.toList.map toString))
