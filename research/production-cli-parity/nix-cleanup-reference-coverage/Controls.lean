import ReferenceCover
open Patchelf.Elf ClassView StoredNeeded NixReference

def ba (n : Nat) (b : UInt8) : ByteArray := ⟨Array.replicate n b⟩
def check (name : String) (src : ByteArray) (ws : Words) (key : ByteArray)
    (keep : List Nat) (accept expectedQuery : Bool) : IO Unit := do
  let actual := (qualify src ws key keep).isOk
  let observed := query (emit src ws) key
  if actual != accept || observed != expectedQuery then throw (IO.userError name)
  IO.println s!"{name}: source={actual} emitted-query={observed}"

def main : IO Unit := do
  let key := ba 32 97
  check "erase-straddling-old" (ba 7 0 ++ key ++ ba 9 0) [(⟨23,1⟩,ba 1 0)] key [] true false
  check "new-match-at-last-byte" (ba 31 97 ++ ba 1 98) [(⟨31,1⟩,ba 1 97)] key [] false true
  check "uncovered-original" (ba 40 0 ++ key) [(⟨5,1⟩,ba 1 98)] key [] false true
  check "intentional-old" (ba 40 0 ++ key) [(⟨5,1⟩,ba 1 98)] key [40] true true
  check "two-write-straddle" (ba 48 0) [(⟨8,16⟩,ba 16 97),(⟨24,16⟩,ba 16 97)] key [] false true
  check "registered-two-write-straddle" (ba 48 0) [(⟨8,16⟩,ba 16 97),(⟨24,16⟩,ba 16 97)] key [8] true true
  check "file-start" key [(⟨0,1⟩,ba 1 0)] key [] true false
  check "same-value-overlap" key [(⟨1,1⟩,ba 1 97)] key [0] true true
