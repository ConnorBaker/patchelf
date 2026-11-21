import Offers
import Fast
open Patchelf Elf CLI ClassView StoredNeeded OrderedAdd NeededIndex

def unordered (src : ByteArray) (f : Format) (ds : List Demand) (holds : List Span) : Except String Words := do
  let groups := ds.groupByKey Prod.fst
  groups.keys.mapM fun p => do
    let a::bs := (groups[p]?.getD []).map Prod.snd | throw "no dependency slot"
    let cell := f.dynamic.locate .value p
    let hold := holds.any fun s => s.pos ≤ cell.pos && cell.pos + cell.len ≤ s.pos + s.len
    let some n := choose a bs (f.read src cell.pos cell.len) hold | throw "no common dependency index"
    f.stringWord src p 1 n

def bench (n : Nat) (ds : List Demand) (src : ByteArray) (label : String)
    (fn : ByteArray → Format → List Demand → List Span → Except String Words) : IO Unit := do
  let start ← IO.monoNanosNow
  let words ← IO.ofExcept (fn src ⟨false,false⟩ ds [])
  unless words.length == n do throw (IO.userError "dropped slots")
  IO.println s!"{n} {label} {((← IO.monoNanosNow)-start)/1000} us"

def main (args : List String) : IO Unit := do
  let [file,expected] := args | throw (IO.userError "source expected")
  let src ← IO.FS.readBinFile file
  let target ← IO.FS.readBinFile expected
  let (f,ds,holds) ← IO.ofExcept (physical src)
  for (label,fn) in [("old",solve),("stable",bucketSolve),("fast",fastSolve),("hash-order",unordered)] do
    let ws ← IO.ofExcept (fn src f ds holds)
    let out ← IO.ofExcept (DynamicRows.write src ws holds)
    unless out == target do throw (IO.userError "split byte mismatch")
    IO.println s!"split {label} {ds.length} demands, words {ws.map (·.1.pos)}, output {out.size}"
  let ds : List Demand := [(0,[]),(8,[2^32])]
  for pair in [ds,ds.reverse] do
    for (name,fn) in [("old",solve),("stable",bucketSolve),("fast",fastSolve),("hash-order",unordered)] do
      let outcome := match fn src f pair [] with | .error e => e | .ok _ => "unexpected success"
      IO.println s!"{pair.map Prod.fst} {name} {outcome}"
  for n in [8,128,512,2048,4096] do
    let xs := (List.range n).map fun i => (8*i,[1,2,1])
    let data := ByteArray.mk (Array.replicate (8*n) 0)
    for (label,fn) in [("old",solve),("stable",bucketSolve),("fast",fastSolve)] do
      bench n (xs++xs) data label fn
