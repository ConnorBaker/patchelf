import Patchelf.Elf.ClassCacheInvalidation
open Patchelf.Elf.ClassView

/-- Reselect the original class reader, page worlds and selected object in each file. -/
def selectedByte (src : ByteArray) (table row : Nat) : Except String (List (Nat × Option ByteArray)) := do
  let v ← view src
  let locs ← objectLocationsWith v src (2^32) false (fun t r => t != table || r != row)
  need (locs.length == 1) "missing object"
  v.worldValues src .both fun _ layers _ => do
    let [(_,_,_,1,payload)] ← objectValues v src layers locs | throw "missing byte"
    return payload

def main (args : List String) : IO Unit := do
  let [name,t,r] := args | throw (IO.userError "file table row")
  let rows ← IO.ofExcept (selectedByte (← IO.FS.readBinFile name) t.toNat! r.toNat!)
  for (page,payload) in rows do
    IO.println s!"{page} {(payload >>= (·[0]?)).getD 0}"
