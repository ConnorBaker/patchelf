import Lean
open Lean
def main (args : List String) : IO Unit := do
  let [n] := args | throw (IO.userError "module")
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := n.toName}] {}
  for m in env.header.modules do IO.println m.module
