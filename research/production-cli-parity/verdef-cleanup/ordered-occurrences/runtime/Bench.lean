import Patchelf.Elf.VersionDefinitions
open Patchelf.Elf.ClassView

@[extern "bench_reset"] opaque reset : IO Unit
@[extern "bench_report"] opaque report : IO Unit

@[noinline] def sample (data : ByteArray) : IO Nat := do
  match readVersionDefinitions data with
  | .error msg => throw <| IO.userError msg
  | .ok defs =>
    let some (i,s) := defs.names.back? | throw <| IO.userError "missing version name"
    return defs.names.size + i + s.size

def main (args : List String) : IO Unit := do
  let [file,n] := args | throw <| IO.userError "FILE REPETITIONS"
  let some reps := n.toNat? | throw <| IO.userError "invalid repetitions"
  let inputs := #[← IO.FS.readBinFile file, ← IO.FS.readBinFile file]
  for i in [:5] do
    let _ ← sample inputs[i%2]!
  reset
  let start ← IO.monoNanosNow
  let mut sum := 0
  for i in [:reps] do
    sum := sum + (← sample inputs[i%2]!)
  let elapsed := (← IO.monoNanosNow) - start
  report
  IO.println s!"{elapsed} {sum}"
