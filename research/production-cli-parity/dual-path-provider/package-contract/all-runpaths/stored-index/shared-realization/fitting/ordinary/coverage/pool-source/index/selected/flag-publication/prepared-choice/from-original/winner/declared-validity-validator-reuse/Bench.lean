import Geo
open Patchelf.Elf

def verdict : Except ValidateFailure Unit → String
  | .ok _ => "ok"
  | .error e => e.message

def main (args : List String) : IO Unit := do
  let [file, count] := args | throw <| IO.userError "file count"
  let bs ← IO.FS.readBinFile file
  let n := count.toNat!
  let variants := #[("prior", validateBytes), ("parsed", Geometry.validateBytes)]
  for round in [:3] do
    for k in [:2] do
      let (tag, f) := variants[(round + k) % 2]!
      let clock ← IO.monoNanosNow
      let mut observed := ""
      for _ in [:n] do
        observed := verdict (f bs)
      let took := (← IO.monoNanosNow) - clock
      IO.println s!"{file}\t{round}\t{tag}\t{n}\t{took}\t{observed}"
