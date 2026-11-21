import Prefix
import CacheChain
import RoleDemand
open Patchelf Elf ClassView StoredNeeded I386Image MappedRequirements
namespace CacheRemoval
set_option smartUnfolding false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000
def relatedGnu (f : Format) (x y : Role) := x.requirements=y.requirements ∧ x.definitions=y.definitions ∧
  x.symbols.exports=y.symbols.exports ∧
  (x.symbols.table?.map (VersionReference.bindings f (x.requirements.map fun e => (e.provider,e.requirement.2))
    [] (!(x.dynamic.2.any (·.1==0x6ffffffc))))) =
  (y.symbols.table?.map (VersionReference.bindings f (y.requirements.map fun e => (e.provider,e.requirement.2))
    [] (!(y.dynamic.2.any (·.1==0x6ffffffc)))))
private local instance : DecidableEq ByteArray := fun ⟨xs⟩ ⟨ys⟩ =>
  decidable_of_iff (xs=ys) (by simp)
deriving instance DecidableEq for Span, MappedVersym.Lookup, VersionReference.Request, VersionReference.Binding
def roleGnu (v : View) (src : ByteArray) (p : CacheErasure) (dep : Words)
    (g : (model src (p.words++dep) v.format).Frame) (ls : List LoadPages) (o : Nat) :
    Except String {r : Role×Role // readRole v src ls o=.ok r.1 ∧
      readRole (model src (p.words++dep) v.format).v (p.output (emit src dep)) ls o=.ok r.2 ∧ relatedGnu v.format r.1 r.2} := do
  let ws := p.words++dep
  let m := model src ws v.format
  let ⟨⟨base,rows⟩,dynamic⟩ ← getRead (v.mappedDynamic src ls o)
  let ⟨⟨addr,pool⟩,pr⟩ ← getRead (v.mappedPool src ls rows)
  let ⟨refs,rr⟩ ← getRead (refStrings pool rows)
  let q ← readPrefix m g ls o
  let ⟨bytes,_,target⟩ ← ModeObjects.protectedRead v src ws ls q.address q.length
  let ⟨original⟩ ← demand (bytes=pool ∧ q.address=addr) "original pool extent or coordinate differs"
  have same : q.pool=pool := by
    have h := q.bytes
    rw [show m.out=emit src ws from fixed_out] at h
    change v.runtimeBytes (some ls) (emit src ws) q.address q.length=.ok q.pool at h
    exact (Except.ok.inj (h.symm.trans target)).trans original.1
  let ⟨afterRefs,refRead⟩ ← getRead (refStrings pool q.rows)
  let ⟨roots⟩ ← demand (q.rows.filter (·.1==0x6ffffffe)=rows.filter (·.1==0x6ffffffe)) "runtime VERNEED root changed"
  let ⟨df⟩ ← demand (q.rows.filter (·.1==0x6ffffffc)=#[] ∧ rows.filter (·.1==0x6ffffffc)=#[] ∧
     q.rows.any (·.1==0x6ffffffc)=false ∧ rows.any (·.1==0x6ffffffc)=false) "requires absence of VERDEF"
  let ⟨req,oldReq,newReq⟩ ← requirements v src p dep ls pool rows
  let ⟨prior,pread⟩ ← getRead (MappedVersym.observeRows v src ls base rows pool)
  let ⟨next,nread⟩ ← ReadProjection.projectedSymbol src ws m.v ls q.base q.rows pool
  let binds := VersionReference.bindings v.format (req.map fun e => (e.provider,e.requirement.2)) [] true
  let ⟨equiv⟩ ← demand (prior.exports=next.exports ∧ prior.table?.map binds=next.table?.map binds)
    "projected symbol or version meaning differs"
  let old : Role := ⟨o,(base,rows),(addr,pool),refs,req,prior,[]⟩
  let fresh : Role := ⟨o,(q.base,q.rows),(q.address,pool),afterRefs,req,next,[]⟩
  have dst : p.output (emit src dep)=m.out := (scheduled p src dep).trans fixed_out.symm
  return ⟨(old,fresh),by
    unfold readRole
    rw [dynamic]; simp only [bind,Except.bind]; rw [pr]; dsimp only; rw [rr,oldReq,pread]
    simp [MappedDefinitions.atRows,df.2.1,bind,Except.bind,pure,Except.pure,old],by
    have h := newReq m.v rfl q.rows roots
    rw [dst] at h ⊢
    have ss := nread
    conv at ss => lhs; arg 2; rw [←show m.out=emit src ws from fixed_out]
    unfold readRole
    rw [q.dynamic]; simp only [bind,Except.bind]; rw [q.poolRead]; dsimp only; rw [same]
    rw [refRead,h,ss]
    simp [MappedDefinitions.atRows,df.1,bind,Except.bind,pure,Except.pure,fresh],by
    simp only [old,fresh,relatedGnu,df.2.2.1,df.2.2.2]
    exact ⟨trivial,trivial,equiv.1,equiv.2⟩⟩
end CacheRemoval
