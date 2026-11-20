import After
open Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "source")
  let a ← IO.ofExcept (advanceFamily (← IO.FS.readBinFile path))
  let ks := List.range' 1 a.lastStart
  IO.println s!"{ks.length} starts, {(ks.filter a.aligned).length} aligned, {(ks.filter (fun k => (a.plan k).isSome)).length} plans"
