import Lean
open Lean
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules (args.toArray.map fun s => {module := String.toName s : Import}) {} 0
  for n in env.header.moduleNames do IO.println n
