import Projection
open Patchelf.Elf Patchelf.Elf.ClassView MappedPathSet
open PoolReview
def main : IO Unit := do
  let mut count := 0
  for pool in [[],[0],[0,255,0,255,0],[1,2,0,3,0],[0,0],[0,3],[1,2,3], [1,2,0,1,2,0]] do
    let pool : ByteArray := ⟨pool.toArray⟩
    for ns in [[],[[]],[[255],[255]],[[2,0,3]],[[1,2],[2]],[[],[255]]] do
      let ns := ns.map fun (b : List UInt8) => ByteArray.mk b.toArray
      for t in [[],[0],[255],[1,2],[1,2,0,3],[1,2,3,4,5,6,7,8]] do
        let t : ByteArray := ⟨t.toArray⟩
        for extra in [[],[Span.mk 0 0],[⟨1,3⟩],[⟨1,7⟩,⟨3,9⟩],[⟨15,9⟩]] do
          unless slot pool t ns extra == spellingIndex pool t ns extra do throw (IO.userError "slot difference")
          count := count+1
  IO.println s!"{count} actual spellingIndex comparisons passed"
