import MipsVersionChain
import ModeVirtualFrame
open Patchelf Elf ClassView StoredNeeded MappedRequirements
open Fields.VersionGrowth VersionSupport.PoolRecords
namespace ModeVersions
/-- VERSION records select their own virtual windows. Keeping these actual
windows preserves both provider text and the full ordered auxiliary chain. -/
def chain (v : View) (src : ByteArray) (ws : Words) (layers : List LoadPages) (pool : StringTable) (base : Nat) :
    Except String {xs // readChain v src layers pool base=.ok xs ∧
                         readChain v (emit src ws) layers pool base=.ok xs} := do
  let old : Image := ⟨v,src,layers,pool,base⟩
  let new_ : Image := ⟨v,emit src ws,layers,pool,base⟩
  match seen : readDemandChain v src layers pool base with
  | .error e => throw e
  | .ok entries =>
    if held : ∀ e∈entries, base≤e.address ∧ ∀ s∈e.reads,
        base≤s.pos ∧ s.pos%4=0 ∧ s.pos+16≤256^v.format.word ∧
        (ModeObjects.protectedRead v src ws layers s.pos 16).isOk=true then
      have kept (e) (he : e∈entries) : ValidEntry old new_ e := by
        refine ⟨?_,fun _ _ _ h => h,fun _ _ _ _ _ h => h⟩
        intro t mem
        obtain ⟨lo,aligned,limit,reads⟩ := (held e he).2 t mem
        simp only [Backed,translate,old,new_,Nat.add_sub_of_le lo,Image.read]
        refine ⟨lo,aligned,limit,?_⟩
        cases h : ModeObjects.protectedRead v src ws layers t.pos 16 with
        | error err => rw [h] at reads; contradiction
        | ok data => exact data.property.2.trans data.property.1.symm
      have same : entries.map (moveEntry old new_)=entries := by
        refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
        intro e he
        have tail : e.reads.map (move old new_)=e.reads := by
          refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
          intro t ht
          have lo := ((held e he).2 t ht).1
          cases t
          simp_all [move,translate,old,new_]
        simp [moveEntry,translate,old,new_,(held e he).1,tail]
      have next := chain_ok old new_ rfl (by simp [old,new_,emit_size]) seen kept
      have unchanged := same ▸ next
      match packed : entries.mapM (materialize src.size layers pool) with
      | .error e => throw e
      | .ok ls => return ⟨ls,(acquired v src layers pool seen).trans packed,by
          rw [acquired v (emit src ws) layers pool unchanged,emit_size]; exact packed⟩
    throw "original mapped GNU version record conflicts with path tag"
end ModeVersions
