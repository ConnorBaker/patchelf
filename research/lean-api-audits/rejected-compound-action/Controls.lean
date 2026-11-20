import Action
open Patchelf Patchelf.Elf ClassView CompoundAction

def b := String.toUTF8
def main : IO Unit := do
 let old := #[(1,b "a"),(1,b "a"),(29,b "path")]
 let added := addedDynamicStrings [b "z",b "a",b "z"] old
 unless added == #[(1,b "a"),(1,b "z"),(1,b "a"),(1,b "a"),(29,b "path")] do
  throw (IO.userError "ADD order/duplicates differ")
 let renamed := (#[(1,some (b "a")),(1,some (b "a")),(14,some (b "a")),(15,some (b "old"))] : PathStrings).map
   (mapRow (StoredNeeded.rename [(b "a",b "b")]))
 unless renamed == #[(1,some (b "b")),(1,some (b "b")),(14,some (b "a")),(15,some (b "old"))] do
  throw (IO.userError "provider occurrence/order differs")
 let collapsed := step (StoredNeeded.rename [(b "a",b "x"),(b "b",b "x")]) #[] #[(1,some (b "a")),(1,some (b "b"))]
 unless collapsed == #[(1,some (b "x")),(1,some (b "x"))] do
  throw (IO.userError "replacement normalized source duplicates")
 IO.println "PASS: actual ADD sort/dedup request only; existing duplicates retained; simultaneous provider rename; collapsed duplicates retained"
