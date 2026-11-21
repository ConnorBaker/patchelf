import Lean
open Lean

def main (names : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  for name in names do
    let env ← importModules #[{module := name.toName}] {}
    for m in env.header.moduleNames do IO.println m
