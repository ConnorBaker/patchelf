import Registered
import Linked
open Patchelf Elf ClassView MappedPathSet MappedCertificate PoolSource StoredNeeded I386Image
namespace SingleSource

def Project.mappedNames (q : Project src raw force) (i j : Nat) (old : PathNameRole) :
    Except String (PLift (mappedRead (image q.p src) i j=pathRoleStrings (copied q.p raw) (rows q old))) := do
  let m := q.p.model src q.s.view.format
  let rs := rows q old
  let ⟨ws,elect⟩ ← getRead (phtWorlds m.v m.ph .both)
  let ⟨some (pg,ls,os),hw⟩ ← getRead (pure (ws[i]?) : Except String _) | throw "missing world"
  let ⟨some o,ho⟩ ← getRead (pure (os[j]?) : Except String _) | throw "missing origin"
  let ⟨(_,_,va,actualRows),eq,got⟩ ← atOrigin m q.frame i j rs
  have aw : ws[i]?=some (pg,ls,os) := Except.ok.inj hw
  have ao : os[j]?=some o := Except.ok.inj ho
  have dyn : m.v.mappedDynamic m.out ls o=.ok (va,rs) := by
    rw [MappedCertificate.actual,m.parsed q.frame] at got
    dsimp only [bind,Except.bind] at got
    rw [(worlds (m:=m) q.frame).trans elect] at got
    simp only [aw,ao] at got
    cases h : m.v.mappedDynamic m.out ls o with
    | error e => simp [h] at got
    | ok x =>
      obtain ⟨addr,r⟩ := x
      simp [h,pure,Except.pure] at got
      exact congrArg Except.ok (Prod.ext got.2.2.1 (got.2.2.2.trans eq))
  let coord := fun t => dynamicValue rs t "runtime string-table coordinate" "missing tag"
  let ⟨a,ha⟩ ← getRead (coord 5)
  let ⟨n,hn⟩ ← getRead (coord 10)
  let ⟨shape⟩ ← demand (a=q.p.address ∧ n=q.p.area.len) "projected pool coordinates"
  let ⟨origin⟩ ← mapped m q.frame ls q.p.area q.p.address
  have pool : m.v.mappedPool m.out ls rs=.ok (q.p.address,copied q.p raw) := by
    unfold View.mappedPool
    change (do let a ← coord 5; let n ← coord 10; let b ← m.v.runtimeBytes (some ls) m.out a n; pure (a,b)) = _
    rw [ha,hn]; dsimp only [bind,Except.bind]
    rw [shape.1,shape.2,View.runtimeBytes,origin]
    change .ok (q.p.address,q.p.area.bytes m.out) = (Except.ok (ε:=String) _)
    rw [show m.out=image q.p src from model_out,q.first.wire]
  return ⟨by
    rw [←show m.out=image q.p src from model_out,mappedRead,m.parsed q.frame]; dsimp only [bind,Except.bind]
    rw [(worlds (m:=m) q.frame).trans elect]; dsimp only [bind,Except.bind]
    simp only [roleAt,aw,ao,pure,Except.pure,dyn,pool]
    rfl⟩
end SingleSource
