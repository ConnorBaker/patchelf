import ModeChain
import Patchelf.Elf.ClassCacheInvalidation
open Patchelf Elf ClassView StoredNeeded MappedRequirements
namespace CacheRemoval
theorem scheduled (p : CacheErasure) (src : ByteArray) (dep : Words) :
    p.output (emit src dep) = emit src (p.words ++ dep) := by
  simp [CacheErasure.output,emit,List.foldr_append]

private theorem sameFormat (v w : View) (h : w.format=v.format) (src : ByteArray)
    (layers : List LoadPages) (bytes : ByteArray) (rows : Array (Nat×Nat)) :
    atRows w src layers rows bytes=atRows v src layers rows bytes := by
  cases v; cases w; cases h; rfl

/-- Only the original is read. The surviving GNU requirement root selects every
    parent/auxiliary record; writes in either stage must preserve those reads. -/
def requirements (v : View) (src : ByteArray) (p : CacheErasure) (dep : Words)
    (layers : List LoadPages) (pool : ByteArray) (rows : Array (Nat×Nat)) : Except String
    {entries // atRows v src layers rows pool=.ok entries ∧ ∀ w : View, w.format=v.format →
        ∀ rs : Array (Nat×Nat), rs.filter (·.1==0x6ffffffe)=rows.filter (·.1==0x6ffffffe) →
        atRows w (p.output (emit src dep)) layers rs pool=.ok entries} := do
  let ws := p.words ++ dep
  match selected : rows.filter (·.1==0x6ffffffe) with
  | #[] => return ⟨[],by simp [atRows,selected,pure,Except.pure],by
      intro w same rs roots; simp [atRows,roots,selected,pure,Except.pure]⟩
  | #[(_,base)] =>
    let ⟨entries,old,new_⟩ ← ModeVersions.chain v src ws layers ⟨pool⟩ base
    return ⟨entries,by unfold atRows; rw [selected]; exact old,by
      intro w fmt rs roots; rw [sameFormat v w fmt,scheduled]
      unfold atRows; rw [roots,selected]; exact new_⟩
  | _ => throw "duplicate runtime VERNEED"

#print axioms requirements
end CacheRemoval
