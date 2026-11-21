import CacheRole
open Patchelf Elf ClassView StoredNeeded I386Image MappedRequirements
namespace CacheRemoval
set_option smartUnfolding false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000
abbrev PairAt (old : Except String α) (fresh : Except String β) (R : α→β→Prop) :=
  {x : α×β // old=.ok x.1 ∧ fresh=.ok x.2 ∧ R x.1 x.2}
def pairs (xs : List ι) (old : ι→Except String α) (fresh : ι→Except String β)
    (R : α→β→Prop) (at_ : ∀ x, Except String (PairAt (old x) (fresh x) R)) :
    Except String {ps : List (α×β) // xs.mapM old=.ok (ps.map Prod.fst) ∧ xs.mapM fresh=.ok (ps.map Prod.snd) ∧
       ∀ p∈ps,R p.1 p.2} := do
  match xs with
  | [] => return ⟨[],rfl,rfl,by simp⟩
  | x::xs =>
    let ⟨p,a,b,c⟩ ← at_ x
    let ⟨ps,l,r,h⟩ ← pairs xs old fresh R at_
    return ⟨p::ps,by rw [List.mapM_cons,a,l]; rfl,by rw [List.mapM_cons,b,r]; rfl,by
      intro y hy; rcases List.mem_cons.mp hy with e|z
      · exact e ▸ c
      · exact h _ z⟩
theorem mapSide (ps : List (α×β)) (a : α→γ) (b : β→γ) (h : ∀ x∈ps,a x.1=b x.2) :
    (ps.map Prod.fst).map a=(ps.map Prod.snd).map b := by
  simp only [List.map_map]; exact List.map_congr_left h
theorem meanPair (ps : List (Role×Role)) (v w : View) (fmt : w.format=v.format)
    (h : ∀ r∈ps, related v.format r.1 r.2) :
    cacheRoleMeaning v (ps.map Prod.fst)=cacheRoleMeaning w (ps.map Prod.snd) := by
  unfold cacheRoleMeaning rolesMeaning
  rw [fmt,mapSide ps (·.requirements) (·.requirements) (fun x hx => (h x hx).1),
    mapSide ps (·.definitions) (·.definitions) (fun x hx => (h x hx).2.1),
    mapSide ps (·.symbols.exports) (·.symbols.exports) (fun x hx => (h x hx).2.2.1),
    mapSide ps _ (fun r => r.symbols.table?.map (VersionReference.bindings v.format (r.requirements.map fun e => (e.provider,e.requirement.2)) [] (!(r.dynamic.2.any (·.1==0x6ffffffc))))) (fun x hx => (h x hx).2.2.2)]
abbrev grab (v : View) (bs : ByteArray) (w : World) := do
  return (w.1,←w.2.2.mapM (readRole v bs w.2.1))
abbrev val (v : View) (x : Nat×List Role) := (x.1,cacheRoleMeaning v x.2)
local instance : DecidableEq LoadPages := fun a b => by
  cases a; cases b; simp only [LoadPages.mk.injEq]; infer_instance
def retained (src : ByteArray) (p : CacheErasure) (dep : Words) (names : List ByteArray) :
    Except String (PLift (retainCacheRemovalRoles src (p.output (emit src dep))=.ok ())) := do
  let ⟨v,seen⟩ ← getRead (view src)
  let m := model src (p.words++dep) v.format
  let ⟨g⟩ ← m.enroll
  let out := p.output (emit src dep)
  let oldProg := fun i => v.format.field src v.format.program (v.phBase i)
  let ⟨worlds,oe⟩ ← getRead (phtWorlds v oldProg .both)
  let ⟨planned,ne⟩ ← getRead (phtWorlds m.v m.ph .both)
  let ⟨same⟩ ← demand (planned=worlds) "page or PHT origin changed"
  let single (w : World) : Except String (PairAt (grab v src w) (grab m.v out w) (fun a b => val v a=val m.v b)) := do
    let ⟨ps,old,fresh,members⟩ ← pairs w.2.2 _ _ _ (role v src p dep names g w.2.1)
    return ⟨((w.1,ps.map Prod.fst),(w.1,ps.map Prod.snd)),by unfold grab; rw [old]; rfl,by unfold grab; rw [fresh]; rfl,
      Prod.ext rfl (meanPair ps v m.v rfl members)⟩
  let ⟨pages,old,fresh,effects⟩ ← pairs worlds _ _ _ single
  let ⟨eq⟩ ← demand (((pages.map Prod.fst).map (val v)==(pages.map Prod.fst).map (val v))=true)
    "original observer comparison is nonreflexive"
  have dst : out=m.out := (scheduled p src dep).trans fixed_out.symm
  have before : cacheRemovalRoles src=.ok (v,pages.map Prod.fst) := by
    unfold cacheRemovalRoles; rw [seen]; dsimp only [bind,Except.bind]
    rw [oe]; dsimp only [bind,Except.bind]
    change (do let rs ← worlds.mapM (grab v src); pure (v,rs))=_
    rw [old]; rfl
  have after : cacheRemovalRoles out=.ok (m.v,pages.map Prod.snd) := by
    have vw : view out=.ok m.v := dst ▸ m.parsed g
    have nw : phtWorlds m.v (fun i => m.v.format.field out m.v.format.program (m.v.phBase i)) .both=.ok worlds :=
      dst ▸ (programs g .both).trans (ne.trans (congrArg Except.ok same))
    unfold cacheRemovalRoles; rw [vw]; dsimp only [bind,Except.bind]
    rw [nw]; dsimp only [bind,Except.bind]
    change (do let rs ← worlds.mapM (grab m.v out); pure (m.v,rs))=_
    rw [fresh]; rfl
  return ⟨by unfold retainCacheRemovalRoles; rw [before,after]; dsimp only [bind,Except.bind]
             change need (_ == _) _ = _
             rw [←mapSide pages (val v) (val m.v) effects,eq]; rfl⟩

def both (src : ByteArray) (names : List ByteArray) : Except String {out // retainCacheRemovalRoles src out=.ok () ∧
    ∀ a opts, CLI.publishedMipsRoles a opts src out (some (keptDynamicStrings names false))=.ok ()} := do
  let p ← cacheErasure src
  let dep ← planNeededRemoval src names false
  let ⟨r⟩ ← retained src p.val dep.words names
  let ⟨h⟩ ← publication src (p.val.words++dep.words) names
  return ⟨p.val.output (emit src dep.words),r,by rw [scheduled]; exact h⟩
#print axioms both
end CacheRemoval
