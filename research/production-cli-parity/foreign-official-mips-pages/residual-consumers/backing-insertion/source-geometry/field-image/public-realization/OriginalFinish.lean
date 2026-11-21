import Finished
import PathRefs
import DebugWitness
import OriginalDomain
open Patchelf Elf ClassView Fields Fields.Columns
namespace Patchelf.Research.Growth
private def must (why : String) (prop : Prop) [Decidable prop] : Except String (PLift prop) :=
  if h : prop then .ok ⟨h⟩ else .error why
private def value (r : Except String α) : Except String {x // r=.ok x} :=
  match r with | .ok x => .ok ⟨x,rfl⟩ | .error e => .error e
private instance (a : Assignment) (q : Span) : Decidable (compatible a q) := by unfold compatible Apart; infer_instance
private instance (p m es q) : Decidable (Query p m es q) := by unfold Query; infer_instance
private instance (p m es q) : Decidable (Frame p m es q) := by unfold Frame Apart; infer_instance

theorem oldRefs (v : View) (b : ByteArray) (dyn pool : ClassView.Section)
    (rd : v.section b ".dynamic"=.ok dyn) (st : v.section b ".dynstr"=.ok pool)
    (kind : dyn.kind≠8) (rowsOk : v.format.rows b dyn.file=.ok old)
    (seen : v.dynamicStrings b=.ok refs) : refStrings (pool.file.bytes b) old=.ok refs := by
  unfold View.dynamicStrings at seen
  have notEight := beq_eq_false_iff_ne.mpr kind
  simp only [rd,st,notEight,Bool.false_eq_true,ite_false,bind,Except.bind] at seen
  by_cases link : (dyn.kind==6 && pool.kind==3 && v.sections[dyn.link]? == some pool)=true
  · simpa only [link,ite_true,rowsOk,bind,Except.bind] using seen
  · simp only [if_neg link] at seen; cases seen

def fromRows (o : Origins) (b text : ByteArray) (refs : Array Ref)
    (h : SourceLayout o b text refs page) (p : PlacementImage) (format : p.format=o.f) (es : List Assignment) :
    Except String (FinishRights o b text refs p es) := do
  let v := o.v
  let d := o.dyn.file
  let m := o.move b text
  let w := projected v p es
  let pool := {o.pool with addr:=m.addr,file:=m.file}
  let ⟨old,read⟩ ← value (p.format.rows b d)
  let rows : Array Row := old.map (pathRow (o.pool.file.bytes b).size 15 m.addr m.file.len)
  let ⟨g⟩ ← geometry v p m es
  let ⟨a,ns⟩ ← originalNames v p m es
  let ⟨dy⟩ ← selected v p es a ".dynamic" o.dyn
  let ⟨st⟩ ← selected v p es a ".dynstr" pool
  let ⟨linked⟩ ← must "linked section kinds/ordinal" (o.dyn.kind=6 ∧ pool.kind=3 ∧ (w.sections[o.dyn.link]? == some pool)=true)
  let ⟨sz⟩ ← must "source pool extent" ((o.pool.file.bytes b).size=o.pool.file.len)
  let ⟨cell⟩ ← must "source row fields" (d.pos+d.len≤p.staged.size+p.advance ∧
    d.len%p.format.dynamic.size=0 ∧ rows.size<d.len/p.format.dynamic.size ∧
    (∀ i : Fin (d.len/p.format.dynamic.size), ∀ k∈[Slot.tag,.value], Query p m es (dynField p.format d i k)) ∧
    (∀ i : Fin rows.size, rows[i].1≠0 ∧ sourceWord p es d i .tag=rows[i].1 ∧ sourceWord p es d i .value=rows[i].2) ∧
    sourceWord p es d rows.size .tag=0)
  let ⟨di,pi,oi,map⟩ ← direct v p m es d rows
  have kind : o.dyn.kind≠8 := by have eq := linked.1; omega
  have cleanRead : o.f.rows b o.dyn.file=Except.ok old := format ▸ read
  have names := oldRefs v b o.dyn o.pool h.dynamic h.strings kind cleanRead h.roles
  have role : refStrings m.payload rows=Except.ok (changed refs (visibleText text)) :=
    path_refs (o.pool.file.bytes b) text old 15 m.addr m.file.len (.inl rfl) names
  let ⟨count⟩ ← must "segment count" (w.segments.size=v.segments.size)
  let ⟨seg⟩ ← must "source opaque segment permissions" (∀ i : Fin v.segments.size, keptKind v.segments[i].kind=true →
    Frame p m es v.segments[i].file ∧ (w.segments[i.val]'(Nat.lt_of_lt_of_eq i.isLt count.symm)).file=Surfaced p v.segments[i].file)
  have segments : SegmentRights v p m es := by
    intro i hk
    exact ⟨_,Array.getElem?_eq_getElem (Nat.lt_of_lt_of_eq i.isLt count.symm),(seg i hk).1,(seg i hk).2⟩
  let R : Prop := (∃ old i r, DebugSource v p m es o.dyn old rows i r) ∨ ∃ old : Array Row, p.format.rows b d=Except.ok old ∧ old.any (fun (t,_) => t==0x70000035)=false
  let repair : PLift R ← if absent : old.any (fun (t,_) => t==0x70000035)=false then pure ((⟨show R from Or.inr ⟨old,read,absent⟩⟩ : PLift R))
    else do
      let ⟨ds,i,r,ok⟩ ← debugSource v p m es o.dyn rows
      pure (⟨show R from Or.inl ⟨ds,i,r,ok.down⟩⟩ : PLift R)
  return ⟨a,pool,rows,di,pi,oi,g,ns,dy,st,linked,rfl,sz,
    ⟨cell.1,cell.2.1,cell.2.2.1,cell.2.2.2.1,cell.2.2.2.2.1,cell.2.2.2.2.2⟩,map.down,role,segments,repair.down⟩
end Patchelf.Research.Growth
