import Patchelf.Elf.PathVersionNeeds
open Patchelf.Elf Patchelf.Elf.ClassView

private def providers (demands : List PathVersionNeeds.Demand) :=
  demands.map fun d => String.fromUTF8! d.1

def main (args : List String) : IO Unit := do
  for path in args do
    let b ← IO.FS.readBinFile path
    let some s ← IO.ofExcept (pathNameSource b) | throw (IO.userError "no path roles")
    let result := PathVersionNeeds.atSource b s
    match result with
    | .error e => IO.println e
    | .ok demands =>
      let linked := demands.1.map providers
      let worlds := demands.2.map fun w => (w.1, w.2.map providers)
      IO.println (repr (linked, worlds))
