import LiveReference
open Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded
namespace NixReference

def Changes (src out : ByteArray) (pairs : List (ByteArray × ByteArray)) : Prop :=
  ∀ pair ∈ pairs, query src pair.1 = true ∧ query out pair.1 = false ∧ query out pair.2 = true

/-- An original local hit supplies its physical offset to the same whole-file query. -/
private def oldHit (src key : ByteArray) (s : Span) : Except String (PLift (query src key = true)) := do
  let some i := (starts (s.bytes src) key).head? | throw "obsolete reference absent from original slot"
  let p := s.pos+i
  if h : p+32 ≤ src.size ∧ src.extract p (p+32) = key then
    return ⟨query_true.mpr ⟨p,mem_starts.mpr h⟩⟩
  else throw "original reference offset is outside file"

def changesResource (src : ByteArray) (slot : MappedPathSet.VersionSlot src)
    (pairs : List (ByteArray × ByteArray)) :
    Except String (PLift (Changes src (emit src [(slot.span,slot.bytes)]) pairs)) := do
  match pairs with
  | [] => return ⟨by simp [Changes]⟩
  | p :: ps =>
    let ⟨original⟩ ← oldHit src p.1 slot.span
    let ⟨no,yes,_⟩ ← slotResourceWide src slot p.1 p.2
    let ⟨tail⟩ ← changesResource src slot ps
    return ⟨fun r mem => by
      rcases List.mem_cons.mp mem with eq | rest
      · exact eq ▸ ⟨original,no,yes⟩
      · exact tail r rest⟩

end NixReference
#print axioms NixReference.changesResource
