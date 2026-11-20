import Patchelf.Elf.PathSymbolNames

open Patchelf.Elf.ClassView

def main (args : List String) : IO Unit := do
  let [original, edited] := args | throw (IO.userError "two paths required")
  let read := fun f => do IO.ofExcept (pathSymbolNames (← IO.FS.readBinFile f))
  let some a ← read original | throw (IO.userError "original outside profile")
  let some b ← read edited | throw (IO.userError "emitted file outside profile")
  IO.println s!"equal={a == b} physical-table-counts={reprStr (a.1.map (·.size))}"
  for (page, roles) in a.2 do
    IO.println s!"page={page} runtime-table-counts={reprStr (roles.map fun r => r.map (·.size))}"
