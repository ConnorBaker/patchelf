import SlotReference
open Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded
namespace NixReference

def Pairs (out : ByteArray) (pairs : List (ByteArray × ByteArray)) : Prop :=
  ∀ pair ∈ pairs, query out pair.1 = false ∧ query out pair.2 = true

def pairsResource (src : ByteArray) (slot : MappedPathSet.VersionSlot src)
    (pairs : List (ByteArray × ByteArray)) :
    Except String (PLift (Pairs (emit src [(slot.span,slot.bytes)]) pairs)) := do
  match pairs with
  | [] => return ⟨by simp [Pairs]⟩
  | p :: ps =>
    let ⟨no,yes,_⟩ ← slotResource src slot p.1 p.2
    let ⟨tail⟩ ← pairsResource src slot ps
    return ⟨fun r mem => by
      rcases List.mem_cons.mp mem with eq | rest
      · exact eq ▸ ⟨no,yes⟩
      · exact tail r rest⟩

end NixReference
#print axioms NixReference.pairsResource
