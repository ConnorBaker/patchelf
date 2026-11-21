import SymbolPair
open Patchelf Elf ClassView StoredNeeded I386Image MappedRequirements
namespace CacheRemoval
set_option smartUnfolding false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000
def related (f : Format) (x y : Role) := x.requirements=y.requirements ∧ x.definitions=y.definitions ∧
  x.symbols.exports=y.symbols.exports ∧
  (x.symbols.table?.map (VersionReference.bindings f (x.requirements.map fun e => (e.provider,e.requirement.2))
    [] (!(x.dynamic.2.any (·.1==0x6ffffffc))))) =
  (y.symbols.table?.map (VersionReference.bindings f (y.requirements.map fun e => (e.provider,e.requirement.2))
    [] (!(y.dynamic.2.any (·.1==0x6ffffffc)))))
def role (v : View) (src : ByteArray) (p : CacheErasure) (dep : Words) (names : List ByteArray)
    (g : (model src (p.words++dep) v.format).Frame) (ls : List LoadPages) (o : Nat) :
    Except String {r : Role×Role // readRole v src ls o=.ok r.1 ∧
      readRole (model src (p.words++dep) v.format).v (p.output (emit src dep)) ls o=.ok r.2 ∧ related v.format r.1 r.2} := do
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
  let ⟨keys⟩ ← demand (enrolled q.rows=(enrolled rows).filter (keepKey pool names)) "changed retained string indices"
  let ⟨roots⟩ ← demand (q.rows.filter (·.1==0x6ffffffe)=rows.filter (·.1==0x6ffffffe)) "runtime VERNEED root changed"
  let ⟨df⟩ ← demand (q.rows.filter (·.1==0x6ffffffc)=#[] ∧ rows.filter (·.1==0x6ffffffc)=#[] ∧
     q.rows.any (·.1==0x6ffffffc)=false ∧ rows.any (·.1==0x6ffffffc)=false) "requires absence of VERDEF"
  let ⟨req,oldReq,newReq⟩ ← requirements v src p dep ls pool rows
  let sym ← symbols v src ws g ls base q.base rows q.rows pool
  let old : Role := ⟨o,(base,rows),(addr,pool),refs,req,(attach sym.symbol sym.left).finish sym.versions,[]⟩
  let fresh : Role := ⟨o,(q.base,q.rows),(q.address,pool),keptDynamicStrings names false refs,req,(attach sym.symbol sym.right).finish sym.versions,[]⟩
  have dst : p.output (emit src dep)=m.out := (scheduled p src dep).trans fixed_out.symm
  return ⟨(old,fresh),by
    unfold readRole
    rw [dynamic]; simp only [bind,Except.bind]; rw [pr]; dsimp only; rw [rr,oldReq,sym.before]
    simp [MappedDefinitions.atRows,df.2.1,bind,Except.bind,pure,Except.pure,old],by
    have h := newReq m.v rfl q.rows roots
    rw [dst] at h ⊢
    have ss := sym.after
    conv at ss => lhs; arg 2; rw [←show m.out=emit src ws from fixed_out]
    unfold readRole
    rw [q.dynamic]; simp only [bind,Except.bind]; rw [q.poolRead]; dsimp only; rw [same]
    rw [refs_removed pool names rows q.rows refs rr keys,h,ss]
    simp [MappedDefinitions.atRows,df.1,bind,Except.bind,pure,Except.pure,fresh],by
    simp only [old,fresh,related,df.2.2.1,df.2.2.2]
    exact ⟨trivial,trivial,rfl,rfl⟩⟩
end CacheRemoval
