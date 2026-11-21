import OwnerLaw
import Source
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image
namespace SingleSource

/-- At each original section ordinal, decode the final rows using the moved declared pool. -/
def Project.linked (q : Project src raw force) (i : Nat) :
    Except String (PLift (∃ ord link old, (links q.s.view)[i]?=some (ord,link) ∧ q.s.linked[i]?=some old ∧
      linkedRead (image q.p src) ord=pathRoleStrings (copied q.p raw) (rows q old))) := do
  let m := q.p.model src q.s.view.format
  let ⟨(ord,link),loc⟩ ← getRead ((links q.s.view)[i]?.elim (.error "missing original linked section") .ok)
  let ⟨some old,hr⟩ ← getRead (pure (q.s.linked[i]?) : Except String _) | throw "missing original linked role"
  let ⟨sec,atSec⟩ ← getRead (m.v.sections[ord]?.elim (.error "missing DYNAMIC") .ok)
  let ⟨pool,atPool⟩ ← getRead (m.v.sections[sec.link]?.elim (.error "missing linked STRTAB") .ok)
  let ⟨shape⟩ ← demand (links q.s.view=links m.v ∧ sec.kind=6 ∧ sec.link=link ∧ pool.kind=3 ∧
      sec.file=old.extent ∧ pool.file=q.p.area ∧ old.pool=q.p.base.pool) "projected source owners"
  let span : Span := ⟨sec.file.pos,sec.file.len/m.format.dynamic.size*m.format.dynamic.size⟩
  let ⟨rs⟩ ← decoded m q.frame span (rows q old)
  return ⟨ord,link,old,(by cases h : (links q.s.view)[i]? <;> simp [h] at loc ⊢; exact loc),Except.ok.inj hr,by
    rw [←show m.out=image q.p src from model_out,linkedRead,m.parsed q.frame]
    dsimp only [bind,Except.bind]; rw [atSec]; dsimp only [bind,Except.bind]; rw [atPool]
    dsimp only [bind,Except.bind]; rw [show m.v.format.rows m.out ⟨sec.file.pos,sec.file.len/m.v.format.dynamic.size*m.v.format.dynamic.size⟩ = _ from rs]; dsimp only [bind,Except.bind]
    rw [shape.2.2.2.2.2.1,model_out,q.first.wire]
    ⟩

end SingleSource
