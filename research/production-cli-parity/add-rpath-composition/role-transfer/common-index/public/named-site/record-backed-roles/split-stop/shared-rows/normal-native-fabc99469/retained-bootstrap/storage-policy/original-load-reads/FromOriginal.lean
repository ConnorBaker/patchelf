import Right
open Patchelf Elf ClassView StoredNeeded PoolAppend BootstrapPrefix
namespace EarlierRoot
private abbrev marked (r : Except String α) : Except String {x // r=.ok x} :=
  MonadAttach.attach (m := ExceptT String Id) r
def needProof (P : Prop) [Decidable P] (reason : String) : Except String (PLift P) :=
  if h : P then .ok ⟨h⟩ else .error reason

def Placement.before (p : Placement) (src : ByteArray) (os : Words) := os ++ schedule p.v.format 0 0 (p.fields src)
private theorem after_ends (p : Placement) (fit : p.Sized src) (words : Words)
    (tree : view (emit src words)=.ok v) (space : ![v.ehdr,v.pht,v.sht].any (·.overlaps ⟨p.dyn.file.pos,p.dyn.payload.size+p.pool.payload.size⟩))
    (before : routing src=.ok ro) (after : routing (emit src words)=.ok rn) (same : (ro==rn)=true) :
    ends p src (emit src words)=.ok (emit src (p.payloads++words)) := by
  simp only [ends,tree,before,after,space,same,need,bind,Except.bind,pure,Except.pure,ite_true]
  rw [install_eq p _ (by simpa only [Placement.Sized,emit_size] using fit),emit_append]

abbrev Worlds := List (Nat × List (List LoadPages × Nat))
def active (v : View) (b : ByteArray) := activeWorlds v (fun i => v.format.field b v.format.program (v.phBase i)) .both

structure Offer (src text : ByteArray) where
  ws : Words
  written : insert src text=.ok (emit src ws)
  vf : View
  interpreted : view (emit src ws)=.ok vf
  uses : Worlds
  activated : active vf (emit src ws)=.ok uses

def offer (src text : ByteArray) : Except String (Offer src text) := do
  let ⟨p,chosen⟩ ← marked (selected src text)
  let ⟨(),ok⟩ ← marked (rights src p)
  let ⟨os,owner⟩ ← marked (SymbolOwners.selections p.v src #[p.dyn,p.pool])
  let ⟨fit⟩ ← needProof (FitsAll (p.fields src) src.size ∧ p.Sized src) "original field or payload bounds"
  let mid := p.before src os
  let ws := p.words src os
  let ⟨headers⟩ ← needProof (Licensed src mid header ∧ Licensed src ws header) "original header rights"
  let ⟨v,t⟩ ← marked (projected src mid)
  let ⟨noOverlap⟩ ← needProof ((![v.ehdr,v.pht,v.sht].any (·.overlaps ⟨p.dyn.file.pos,p.dyn.payload.size+p.pool.payload.size⟩))=true) "payload intersects selected metadata"
  let ⟨ro,origRoute⟩ ← marked (routing src)
  let ⟨rm,nextRoute⟩ ← marked (projectedRouting src mid)
  let ⟨same⟩ ← needProof ((ro==rm)=true) "preparation would change routing"
  let ⟨vf,finalTree⟩ ← marked (projected src ws)
  let ⟨uses,fresh⟩ ← marked (worlds vf src ws)
  return ⟨ws,by
    rw [insert_traverse,←traverse_selected,chosen]
    change guarded src p=_
    rw [after_rights p ok,metadata_eq p src fit.1 owner]
    exact after_ends p fit.2 mid ((project_ok headers.1).symm.trans t) noOverlap origRoute
      ((routing_ok headers.1).symm.trans nextRoute) same,
    vf,(project_ok headers.2).symm.trans finalTree,uses,by simpa only [worlds,field_fn,active] using fresh⟩
end EarlierRoot
