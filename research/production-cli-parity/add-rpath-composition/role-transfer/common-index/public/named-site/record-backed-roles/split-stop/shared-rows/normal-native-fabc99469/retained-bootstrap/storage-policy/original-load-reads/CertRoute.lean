import Roles
open Patchelf Elf ClassView StoredNeeded PoolAppend BootstrapPrefix
namespace EarlierRoot
local instance : DecidableEq Span := fun a b => decidable_of_iff (a.pos=b.pos ∧ a.len=b.len)
  ⟨fun ⟨x,y⟩ => by cases a; cases b; congr,fun e => e ▸ ⟨rfl,rfl⟩⟩
instance : Decidable (Roles pt chosen start a b) := by unfold Roles ValidPrefix EqualUsed; infer_instance

def sourceRoute (p : Placement) (src : ByteArray) (ws : Words) (v : View)
    (target : projected src ws=.ok v) : Except String (PLift (projectedRouting src ws=routing src)) := do
  let ⟨original,h⟩ ← MonadAttach.attach (m := ExceptT String Id) (view src)
  let a := fun i => original.format.field src original.format.program (original.phBase i)
  let b := fun i => fieldAt src ws v.format v.format.program (v.phBase i)
  if shape : original.pht=v.pht ∧ original.segments.size=v.segments.size then
    if rows : ∀ i ∈ List.range original.segments.size,
        Roles original.pht (i==p.load) p.dyn.file.pos (a i) (b i) then
      return ⟨by
        obtain ⟨c,fl⟩ := fromRows _ a b fun i mem => role_effect (rows i mem)
        have law := sameRouting original v a b shape.1
          (by simpa only [indexed,←shape.2] using fl) (by simpa only [←shape.2] using c)
        change (do let w ← projected src ws; routingFields w _)=(do let w ← view src; routingFields w _)
        rw [target,show view src=.ok original from h]
        exact law.symm⟩
    else throw "original program role lacks a retained assignment"
  else throw "original program table geometry moved"
end EarlierRoot
