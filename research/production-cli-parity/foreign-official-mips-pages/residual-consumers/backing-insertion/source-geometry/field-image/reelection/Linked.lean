import ByOrdinal
open Patchelf Elf ClassView Fields
namespace Fields.Columns
structure Selected (v : View) (p : PlacementImage) (es : List Assignment) (old : Span) (name : String)
    (s : ClassView.Section) : Prop where
  index : ∃ i, v.sections.findIdx? (called (old.bytes p.staged) name)=some i ∧ (projected v p es).sections[i]?=some s

theorem linked (v : View) (p : PlacementImage) (m : Move) (es : List Assignment) (hp : Profile p m es)
    (g : Geometry v p m es) (ns : NameSource v p m es nameArea)
    (dynRole : Selected v p es nameArea ".dynamic" dyn) (poolRole : Selected v p es nameArea ".dynstr" pool)
    (typed : dyn.kind=6 ∧ pool.kind=3 ∧ ((projected v p es).sections[dyn.link]? == some pool)=true)
    (file : pool.file=m.file) (old text : ByteArray) (body : m.payload=old++text.push 0)
    (safe : StringTable.NoNullBytes text)
    (rows : Array Row) (hr : RowProfile p m es dyn.file rows)
    (active : sourceRefs old text rows=.ok refs) (dormant : sourceRefs old text (sourceTail p es dyn.file rows.size)=.ok names) :
    ∃ out, p.emit=.ok out ∧ view out=.ok (projected v p es) ∧
      (do (← view out).dynamicStrings out)=.ok refs ∧
      (do let w ← view out; mipsPathResidual w out (← w.section out ".dynamic") (← w.section out ".dynstr")) =
        .ok (sourceTail p es dyn.file rows.size,names) := by
  let w := projected v p es
  obtain ⟨out,em,rd,tail⟩ := reopened p m es hp w dyn pool rows hr rfl file old text body safe active dormant
  have viewOut := fresh v p m es hp g em
  obtain ⟨di,ds,da⟩ := dynRole.index
  obtain ⟨pi,ps,pa⟩ := poolRole.index
  have d := named_at _ _ _ _ hp g em _ ns ".dynamic" di ds da
  have s := named_at _ _ _ _ hp g em _ ns ".dynstr" pi ps pa
  rw [viewOut] at d s
  change w.section out ".dynamic"=.ok dyn at d
  change w.section out ".dynstr"=.ok pool at s
  refine ⟨out,em,viewOut,?_,?_⟩
  · rw [viewOut]; change w.dynamicStrings out=.ok refs
    have link : (w.sections[dyn.link]? == some pool)=true := typed.2.2
    have notEight : ((6 : Nat) == 8)=false := by decide
    simpa only [View.dynamicStrings,d,s,typed.1,typed.2.1,link,notEight,Bool.false_eq_true,ite_false,beq_self_eq_true,Bool.and_self,
      ite_true,bind,Except.bind,pure,Except.pure] using rd
  · rw [viewOut]; change (do mipsPathResidual w out (← w.section out ".dynamic") (← w.section out ".dynstr"))=_
    rw [d,s]; exact tail
end Fields.Columns
#print axioms Fields.Columns.linked
