import Patchelf.Elf.ClassPlacement
open Patchelf.Elf.ClassView

def early (rows : Array (Nat × Nat)) (tag : Nat) (role : String) : Except String Nat := do
  let mut first := none
  for (t,value) in rows do
    if t == tag then
      if first.isSome then throw s!"expected one {role}"
      first := some value
  first.elim (.error s!"expected one {role}") .ok

def main (argv : List String) : IO Unit := do
  let [algorithm,layout,length,repeats] := argv | throw (IO.userError "algorithm layout length repeats")
  let n := length.toNat!
  let rows := (Array.range n).map fun i => (if (match layout with
    | "one" => i == n/2 | "end" => i == 0 || i+1 == n | "initial" => i < 2
    | "all" => true | _ => false) then 5 else 7, i%8)
  let f := if algorithm == "early" then early else fun rs t msg => dynamicValue rs t msg "unused"
  let started ← IO.monoNanosNow
  let allocated ← IO.getNumHeartbeats
  let mut checksum := 0
  for i in [:repeats.toNat!] do
    let q := f rows (if i%19 == 18 then 10 else 5) "queried"
    checksum := checksum + (match q with | .ok value => value+1000 | .error msg => msg.length)
  let after ← IO.getNumHeartbeats
  let ended ← IO.monoNanosNow
  IO.println s!"{algorithm} {layout} {checksum} {after-allocated} {ended-started}"
