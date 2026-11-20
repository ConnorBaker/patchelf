import FittingRoots
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases CacheRoles
private def run (src : ByteArray) : Except String (Nat × Nat × Nat × List (Nat × Nat × Nat)) := do
  let .ok pe := parse src | throw "original parse failed"
  let body := (FileTrailer.split src pe.elf).body
  let some a := sourceReady body pe.elf | throw "no split-body erasure"
  let some b := sourceReady src pe.elf | throw "no full erasure"
  let original ← view src
  let sm := emit body a.x.val
  let full := emit src b.x.val
  let fit ← view sm
  let large ← view full
  let before := roots original (countAt original src)
  let rs := roots fit (countAt fit sm)
  unless decide (before = rs ∧ rs = roots large (countAt large full)) do throw "selected original/body/full roots differ"
  unless (← PathVersionNeeds.sections src original) == (← PathVersionNeeds.sections sm fit) do throw "different demands"
  let clipped := sm.extract 0 (fit.sht.pos+fit.sht.len-1)
  if (view clipped).isOk then throw "one-byte-short SHT unexpectedly readable"
  return (src.size,body.size,clipped.size,rs.map fun r => (r.area.pos,(r.linked.map (·.2.pos)).getD 0,r.count))
def main (args : List String) : IO Unit := do
  for p in args do
    let r ← IO.ofExcept (run (← IO.FS.readBinFile p))
    IO.println (repr r)
