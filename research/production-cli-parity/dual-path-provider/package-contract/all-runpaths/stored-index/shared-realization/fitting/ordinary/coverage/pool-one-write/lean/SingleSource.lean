import Observer
import Single

open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image
namespace SingleSource

structure Project (src raw : ByteArray) (force : Bool) where
  s : PathNameSource
  p : PoolSource.Plan
  original : pathNameSource src = .ok (some s)
  selected : Single.placement src s raw force = .ok (p.area,p.address,p.words,p.reads)
  oldOwner : ownedSectionSymbols src = .ok p.owners
  base : s.linked[0]? = some p.base
  frame : (p.model src s.view.format).Frame
  first : First src raw p

def acquire (src raw : ByteArray) (force : Bool) : Except String (Project src raw force) := do
  let ⟨some s,h⟩ ← getRead (pathNameSource src) | throw "missing original roles"
  let ⟨some b,hb⟩ ← getRead (pure (s.linked[0]?) : Except String _) | throw "missing linked pool"
  let ⟨(a,v,w,r),hs⟩ ← getRead (Single.placement src s raw force)
  let ⟨os,ho⟩ ← getRead (ownedSectionSymbols src)
  let p : PoolSource.Plan := ⟨b,a,v,w,r,os⟩
  let ⟨lic⟩ ← demand (Licensed src w r) "conflicting source byte"
  let ⟨payload⟩ ← demand (w.any (fun x => decide (x=(a,copied p raw)))=true) "missing appended pool"
  let ⟨frame⟩ ← (p.model src s.view.format).enroll
  return ⟨s,p,h,hs,ho,Except.ok.inj hb,frame,lic,by
    obtain ⟨x,hx,eq⟩ := List.any_eq_true.mp payload
    exact of_decide_eq_true eq ▸ hx⟩

def rows (q : Project src raw force) (r : PathNameRole) : Array (Nat × Nat) := Id.run do
  let tag := if force then 15 else 29
  let newPath := (tag,q.p.base.pool.size)
  let mut result := #[]
  let mut placed := false
  for t in r.rows do
    if pathTag t.1 then
      if !placed then result := result.push newPath
      placed := true
    else
      result := result.push (changes q.p raw t)
  return if placed then result else result.push newPath

def finalOwner (p : PoolSource.Plan) (out : ByteArray) : Except String ByteArray := do
  need (p.owners == (← ownedSectionSymbols out)) "final allocated symbol meaning changed"
  return out

theorem Project.reached (q : Project src raw force) :
    Single.moveRawPool src q.s raw force = finalOwner q.p (image q.p src) := by
  simp only [Single.moveRawPool,q.selected,q.oldOwner,Except.bind,bind]
  rw [DynamicRows.write_useful q.first.license]
  rfl

end SingleSource
