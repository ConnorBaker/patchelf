import Refinement
import Patchelf.Elf.SourceInsertion.GeometrySource
import ModeVirtualFrame
open Patchelf Elf ClassView StoredNeeded MappedRequirements
namespace ModeVersions
def chain (v : View) (src : ByteArray) (ws : Words) (layers : List LoadPages) (pool : StringTable) (base : Nat) :
    Except String {xs // readChain v src layers pool base=.ok xs ∧ readChain v (emit src ws) layers pool base=.ok xs} := do
  let read (va : Nat) := (ModeObjects.protectedRead v src ws layers va 16).map Subtype.val
  let ⟨entries,h⟩ ← I386Image.getRead (Trial.demandWith v.format src.size read pool base)
  have forward (bs : ByteArray) (size : bs.size=src.size)
      (ok : ∀ va, Trial.Preserves (read va) (v.runtimeBytes (some layers) bs va 16)) :
      readDemandChain v bs layers pool base=.ok entries := by
    rw [Trial.sameChain,size]; exact Trial.demandRefines _ _ _ _ _ ok _ _ h
  have old := forward src rfl (by
    intro va x hit; cases s : ModeObjects.protectedRead v src ws layers va 16 with
    | error e => simp [read,s,Except.map] at hit
    | ok b => simp [read,s,Except.map] at hit; exact hit ▸ b.property.1)
  have new_ := forward (emit src ws) emit_size (by
    intro va x hit; cases s : ModeObjects.protectedRead v src ws layers va 16 with
    | error e => simp [read,s,Except.map] at hit
    | ok b => simp [read,s,Except.map] at hit; exact hit ▸ b.property.2)
  let ⟨xs,ok⟩ ← I386Image.getRead (entries.mapM (Trial.materialize src.size (v.runtimeOrigin (some layers) src) pool))
  have origin : v.runtimeOrigin (some layers) (emit src ws)=v.runtimeOrigin (some layers) src := by
    funext va n; simp [View.runtimeOrigin,bind,Except.bind]
  return ⟨xs,by rw [Trial.chain_eq,old]; exact ok,by rw [Trial.chain_eq,new_,emit_size,origin]; exact ok⟩
end ModeVersions
