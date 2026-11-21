import Patchelf.Elf.ClassPlacement
import Patchelf.Elf.ClassCacheNotes
open Patchelf.Elf ClassView

def interpreterWorldValues (v : View) (bs : ByteArray)
    (get : List LoadPages → Nat → Except String α) : Except String (List (Nat × α)) := do
  let row := fun i => v.format.field bs v.format.program (v.phBase i)
  let i ← uniqueIndex v.segments (·.kind == 3) "interpreter segment"
  (← phtWorlds v row .linuxMain).mapM fun (page,layers,origins) => do
    need (origins.all (· == v.pht.pos)) "different main program table"
    return (page, ← get layers (row i .address))

def nameWorlds (v : View) (bs : ByteArray) : Except String (List Nat) := do
  let name ← v.kernelInterpreter bs
  let worlds ← interpreterWorldValues v bs fun layers addr => do
    let bytes ← v.runtimeBytes (some layers) bs addr (name.size+1)
    need (bytes == name.push 0) "mapped interpreter name differs"
  return worlds.map Prod.fst

/-- Diagnostic resource bound for an independent mapped string, allowing an old name different from the requested one. -/
def mappedName (v : View) (bs : ByteArray) (layers : List LoadPages) (addr : Nat) : Except String ByteArray := do
  let mut name := ByteArray.empty
  for i in [:4096] do
    need (addr+i < 256^v.format.word) "mapped interpreter address overflow"
    let origin ← initialOffset layers bs.size (addr+i)
    let byte := (origin.bind (bs[·]?)).getD 0
    if byte == 0 then return name
    name := name.push byte
  throw "mapped interpreter exceeds diagnostic bound"

theorem checked_name {bs : ByteArray} {v : View} {ls : List LoadPages} {addr : Nat} {name : ByteArray}
    (read : v.runtimeBytes (some ls) bs addr (name.size+1) = .ok (name.push 0)) :
    (do let b ← v.runtimeBytes (some ls) bs addr (name.size+1)
        pure ((StringTable.mk b).lookup 0)) = (.ok (some ((StringTable.findNullFrom name 0 0).getD name)) : Except String _) := by
  rw [read]
  apply congrArg Except.ok
  apply StringTable.lookup_of_stored_bytes
  simpa only [ByteArray.size_push,Nat.zero_add] using (ByteArray.extract_zero_size (b := name.push 0))
