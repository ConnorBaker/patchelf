import Lean
open Lean
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  for arg in args do
    let env ← importModules #[{module := arg.toName}] {}
    for n in env.header.moduleNames do IO.println s!"{arg}\t{n}"
