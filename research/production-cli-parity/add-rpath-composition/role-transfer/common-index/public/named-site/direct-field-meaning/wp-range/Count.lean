import Lean
open Lean
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  for n in args do
    let env ← importModules #[{module := n.toName}] {} 0
    IO.println (n ++ " " ++ String.intercalate " " (env.header.moduleNames.toList.map toString))
