import RefTrial
import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.ClassView.RefTrial
@[noinline] def run (mode : String) (pool : ByteArray) (rows : Array (Nat × Nat)) : Nat :=
  match (if mode == "staged" then refStrings else if mode == "fused" then fused else old) pool rows with
  | .ok a => a.size+1
  | .error _ => 0
def main (args : List String) : IO Unit := do
  let [src,mode,profile,count] := args | throw (IO.userError "source mode profile runs")
  let bytes ← IO.FS.readBinFile src
  let (r,_) ← IO.ofExcept (StoredRunpath.read bytes)
  let pool := r.head.pool.file.bytes bytes
  let rs := r.rows.toArray
  let n := if profile == "package" then rs.size else 2048
  let rows := (Array.range n).map fun k =>
    if profile == "sparse" then (if k%32 == 0 then 14 else 7,0)
    else if profile == "dense" then (14,0)
    else if profile == "failed-first" then (14,if k == 0 then pool.size else 0)
    else rs[k%rs.size]!
  let second := pool.extract 0 (pool.size-1)
  let mut sum := 0
  let start ← IO.monoNanosNow
  for i in [:count.toNat!] do
    -- Two genuinely distinct operands preclude a single hoisted pure result.
    sum := sum + run mode (if i%2 == 0 then pool else second) rows
  IO.println s!"{(← IO.monoNanosNow)-start} {sum}"
