import Patchelf.Elf.ClassPlacement
open Patchelf Elf ClassView
def main (args : List String) : IO Unit := do
  let [a,b] := args | throw (IO.userError "original and edited loader")
  let src ← IO.FS.readBinFile a; let dst ← IO.FS.readBinFile b
  let old ← IO.ofExcept (runtimeRelocations src); let new ← IO.ofExcept (runtimeRelocations dst)
  let changed := (old.2.zip new.2).map fun (t,u) =>
    (t.role, (List.range t.records.size).filterMap fun j =>
      if t.records[j]?=u.records[j]? then none else some (j,t.records[j]!,u.records[j]!))
  let actual := retainRuntimeRelocations src dst
  unless (match actual with | .error e => e=="path edit changes runtime relocations" | _ => false) do throw (IO.userError (reprStr actual))
  IO.println (repr (changed,actual))
