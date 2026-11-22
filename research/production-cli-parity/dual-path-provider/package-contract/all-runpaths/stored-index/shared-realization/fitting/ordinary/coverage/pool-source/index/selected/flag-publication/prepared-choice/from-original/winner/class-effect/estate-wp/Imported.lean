import Lean
open Lean
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `ClassPublic}] {}
  for n in env.header.moduleNames do IO.println n
