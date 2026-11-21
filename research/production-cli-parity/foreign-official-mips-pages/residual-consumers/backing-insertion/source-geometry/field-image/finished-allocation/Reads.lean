import Runtime
import Linked
import Counted
open Patchelf Elf ClassView Fields Fields.Columns
namespace Patchelf.Research.Growth
theorem namedCounted (v : View) (p : PlacementImage) (m : Move) (es : List Assignment) (hp : Profile p m es)
    (g : Geometry v p m es) (ns : NameSource v p m es nameArea)
    (dynRole : Selected v p es nameArea ".dynamic" dyn) (poolRole : Selected v p es nameArea ".dynstr" pool)
    (typed : dyn.kind=6 ∧ pool.kind=3 ∧ ((projected v p es).sections[dyn.link]? == some pool)=true)
    (file : pool.file=m.file) (rows : Array Row) (hr : RowProfile p m es dyn.file rows)
    (em : p.emit=.ok out) (source : refStrings m.payload rows=.ok refs) :
    (projected v p es).dynamicStrings out=.ok refs := by
  let w := projected v p es
  obtain ⟨_,em',_,poolBytes,_,_⟩ := image p m es hp
  rw [em] at em'; cases em'
  have rowsOk : w.format.rows out dyn.file=.ok rows := activeRows p m es hp em dyn.file rows hr
  have viewOut := fresh v p m es hp g em
  obtain ⟨di,ds,da⟩ := dynRole.index
  obtain ⟨pi,ps,pa⟩ := poolRole.index
  have d := named_at _ _ _ _ hp g em _ ns ".dynamic" di ds da
  have s := named_at _ _ _ _ hp g em _ ns ".dynstr" pi ps pa
  rw [viewOut] at d s
  change w.section out ".dynamic"=.ok dyn at d
  change w.section out ".dynstr"=.ok pool at s
  change w.dynamicStrings out=.ok refs
  have link : (w.sections[dyn.link]? == some pool)=true := typed.2.2
  have notEight : ((6 : Nat) == 8)=false := by decide
  simp only [View.dynamicStrings,d,s,typed.1,typed.2.1,link,notEight,Bool.false_eq_true,ite_false,
    beq_self_eq_true,Bool.and_self,ite_true,bind,Except.bind,pure,Except.pure,rowsOk,file,poolBytes]
  exact source

theorem directCounted (v : View) (p : PlacementImage) (m : Move) (es : List Assignment) (hp : Profile p m es)
    (g : Geometry v p m es) (em : p.emit=.ok out) (d : Span) (rows : Array Row) (hr : RowProfile p m es d rows)
    {dyn poolOwner dynOwner : Fin (projected v p es).segments.size} (hd : Direct v p m es d rows dyn poolOwner dynOwner) (source : refStrings m.payload rows=.ok refs) :
    runtimeStrings (projected v p es) out=.ok refs := by
  let w := projected v p es
  obtain ⟨z,hz,_,poolBytes,_,_⟩ := image p m es hp
  rw [em] at hz; cases hz
  have header := openedRecord p m es hp em _ _ _ g.header
  have machine : w.format.field out w.format.header 0 .machine≠3 := by
    change p.format.field out p.format.header 0 .machine≠3
    rw [header]; exact hd.foreign
  have other : w.i386Pages out=none := by simp [View.i386Pages,View.linuxI386,machine,guard]
  have loadD := sourceBacking v p m es hp g em _ _ _ hd.addr
  have loadP := sourceBacking v p m es hp g em _ _ _ hd.pool
  have fields := phtFields v p m es hp g em dyn
  have decoded := activeRows p m es hp em d rows hr
  have rtab : dynamicValue rows 5 "runtime string-table coordinate" "missing tag"=.ok m.addr := by
    unfold dynamicValue; rw [hd.table]; rfl
  have rsz : dynamicValue rows 10 "runtime string-table coordinate" "missing tag"=.ok m.file.len := by
    unfold dynamicValue; rw [hd.size]; rfl
  have select : w.directStringRole out "DYNAMIC runtime mapping differs from its file origin"
      "runtime string-table coordinate" "missing tag"=.ok ⟨d,rows,m.file⟩ := by
    have choice : uniqueIndex w.segments (·.kind==2) "runtime DYNAMIC"=.ok dyn.val := hd.elected
    change w.format.field out w.format.program (w.phBase dyn.val)=_ at fields
    change w.backing out _ d.len=.ok d at loadD
    change w.backing out _ m.file.len=.ok m.file at loadP
    change w.format.rows out d=.ok rows at decoded
    unfold View.directStringRole
    simp only [choice,fields,hd.extent,loadD,hd.offset,beq_self_eq_true,need,ite_true,
      decoded,rtab,rsz,loadP,bind,Except.bind,pure,Except.pure]
  change runtimeStrings w out=.ok refs
  simp only [runtimeStrings,other,select,bind,Except.bind,pure,Except.pure,poolBytes]
  exact source
end Patchelf.Research.Growth
