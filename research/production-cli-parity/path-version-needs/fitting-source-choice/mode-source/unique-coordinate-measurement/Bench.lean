import Patchelf.Elf.ClassPlacement
open Patchelf.Elf.ClassView

def workload (n : Nat) (mode : String) := Id.run do
  let mut rows := #[]
  for i in [:n] do
    let hit : Bool := match mode with
      | "one" => i == n/2
      | "two" => i == 0 || i+1 == n
      | "all" => true
      | _ => false
    rows := rows.push (if hit then 5 else 7,i+111)
  return rows

def main (args : List String) : IO Unit := do
  let [size, times, mode] := args | throw (IO.userError "rows repeats layout")
  let rows := workload size.toNat! mode
  let start ← IO.monoNanosNow
  let h₁ ← IO.getNumHeartbeats
  let mut check := 0
  for i in [:times.toNat!] do
    let tag := if i % 19 == 18 then 10 else 5
    let r := dynamicValue rows tag "queried" "unreachable sentinel"
    check := check + (match r with | .ok k => k | .error msg => msg.length)
  let h₂ ← IO.getNumHeartbeats
  let stop ← IO.monoNanosNow
  IO.println s!"{check} {h₂-h₁} {stop-start}"
