import Backing
open Patchelf Elf ClassView Fields
namespace Fields.Columns

theorem activeRows (p : PlacementImage) (m : Move) (es : List Assignment) (hp : Profile p m es)
    (em : p.emit=.ok out) (d : Span) (rows : Array Row) (hr : RowProfile p m es d rows) :
    p.format.rows out d=.ok rows := by
  obtain ⟨z,hz,sz,_,read,_⟩ := image p m es hp
  rw [em] at hz; cases hz
  have each (i : Nat) (hi : i<d.len/p.format.dynamic.size) (k) (hk : k∈[Slot.tag,.value]) :
      p.format.field out p.format.dynamic (d.pos+i*p.format.dynamic.size) k=sourceWord p es d i k :=
    read _ (hr.words ⟨i,hi⟩ k hk)
  exact decode_rows _ _ _ _ (by simpa [Span.within,sz] using hr.valid) hr.aligned hr.room
    (fun i => ⟨(hr.active i).1,(each i.val (Nat.lt_trans i.isLt hr.room) _ (by simp)).trans (hr.active i).2.1,
      (each i.val (Nat.lt_trans i.isLt hr.room) _ (by simp)).trans (hr.active i).2.2⟩)
    ((each _ hr.room _ (by simp)).trans hr.stop)

structure Direct (v : View) (p : PlacementImage) (m : Move) (es : List Assignment) (d : Span) (rows : Array Row)
    (dyn poolOwner dynOwner : Fin (projected v p es).segments.size) : Prop where
  foreign : hdr p es .machine ≠ 3
  elected : uniqueIndex (projected v p es).segments (·.kind == 2) "runtime DYNAMIC" = .ok dyn.val
  addr : SoleMapping (progs v p es) (projected v p es).segments.size (p.staged.size+p.advance) (progs v p es dyn .address) d dynOwner
  extent : progs v p es dyn .fileSize=d.len
  offset : progs v p es dyn .offset=d.pos
  table : rows.filter (fun r => r.1 == 5) = #[(5,m.addr)]
  size : rows.filter (fun r => r.1 == 10) = #[(10,m.file.len)]
  pool : SoleMapping (progs v p es) (projected v p es).segments.size (p.staged.size+p.advance) m.addr m.file poolOwner

theorem runtime (v : View) (p : PlacementImage) (m : Move) (es : List Assignment) (hp : Profile p m es)
    (g : Geometry v p m es) (em : p.emit=.ok out) (d : Span) (rows : Array Row) (hr : RowProfile p m es d rows)
    {dyn poolOwner dynOwner : Fin (projected v p es).segments.size} (hd : Direct v p m es d rows dyn poolOwner dynOwner) (old text : ByteArray) (body : m.payload=old++text.push 0)
    (safe : StringTable.NoNullBytes text) (sources : sourceRefs old text rows=.ok refs) :
    (do runtimeStrings (← view out) out)=.ok refs := by
  let w := projected v p es
  have opened := fresh v p m es hp g em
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
  rw [opened]; change runtimeStrings w out=.ok refs
  simp only [runtimeStrings,other,select,bind,Except.bind,pure,Except.pure,poolBytes,body]
  exact source_refs old text rows safe sources
end Fields.Columns
#print axioms Fields.Columns.runtime
