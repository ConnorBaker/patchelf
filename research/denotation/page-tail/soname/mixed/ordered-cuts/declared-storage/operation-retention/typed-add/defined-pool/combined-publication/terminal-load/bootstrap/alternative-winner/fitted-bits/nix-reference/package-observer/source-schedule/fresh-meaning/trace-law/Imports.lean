import Lean
open Lean
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  for root in args do
    let e ← importModules #[{module:=root.toName}] {}
    IO.println s!"{root} {e.header.moduleNames.size} {e.header.moduleNames.contains `Std.Do.Triple.SpecLemmas}"
