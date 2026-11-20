import Patchelf.Elf.StoredRunpathReader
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

@[noinline] def fromArray (rs : Array (Nat × Nat)) (tag : Nat) :=
  (StoredRunpath.uniqueValue rs.toList tag).mapError (fun _ => "expected one queried")
@[noinline] def fromList (rs : List (Nat × Nat)) (tag : Nat) :=
  (StoredRunpath.uniqueValue rs tag).mapError (fun _ => "expected one queried")

def main (args : List String) : IO Unit := do
  let [size, times, mode, carrier] := args | throw (IO.userError "rows repeats layout")
  let rows := workload size.toNat! mode
  let existing := rows.toList
  let start ← IO.monoNanosNow
  let h₁ ← IO.getNumHeartbeats
  let mut check := 0
  for i in [:times.toNat!] do
    let tag := if i % 19 == 18 then 10 else 5
    let r := if carrier == "list" then fromList existing tag else fromArray rows tag
    check := check + (match r with | .ok k => k | .error msg => msg.length)
  let h₂ ← IO.getNumHeartbeats
  let stop ← IO.monoNanosNow
  IO.println s!"{check} {h₂-h₁} {stop-start}"
