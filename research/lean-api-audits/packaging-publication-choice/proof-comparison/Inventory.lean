import Lean
open Lean
def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  for s in args do
    let env ← Lean.importModules #[{ module := s.toName }] {}
    for n in env.header.moduleNames do IO.println s!"{s} {n}"
