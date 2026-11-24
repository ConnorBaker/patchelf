import Lean
open Lean
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := (args.headD "Main").toName}] {}
  for m in env.header.moduleNames do IO.println m
