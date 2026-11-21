import Writable
import Runtime
import DebugWord
open Patchelf Elf ClassView Fields
namespace Fields.Columns
abbrev repairSpan (f : Format) (d : Span) (i : Nat) :=
  f.dynamic.locate .value (d.pos+i*f.dynamic.size)
abbrev referent (p : PlacementImage) (dyn : ClassView.Section) (index rel : Nat) :=
  (dyn.addr+index*p.format.dynamic.size+rel)%256^p.format.word

structure DebugSource (v : View) (p : PlacementImage) (m : Move) (es : List Assignment)
    (dyn : ClassView.Section) (oldRows newRows : Array Row) (index rel : Nat) : Prop where
  format : p.format=v.format
  arch : hdr p es .machine=8
  sourceDyn : v.section p.staged ".dynamic"=.ok dyn
  rows : p.format.rows p.staged dyn.file=.ok oldRows
  active : oldRows.any (fun (tag,_) => tag==0x70000035)=true
  selected : uniqueIndex oldRows (fun (tag,_) => tag==0x70000035) "MIPS relative debug pointer"=.ok index
  oldValue : oldRows[index]?=some (0x70000035,rel)
  targetOrdinal : uniqueIndex newRows (fun (tag,_) => tag==0x70000035) "MIPS relative debug pointer"=.ok index
  writable : v.writablePointer p.staged (referent p dyn index rel)=true
  count : (projected v p es).segments.size=v.segments.size
  access : ∀ i : Fin v.segments.size, let srcRow := v.format.field p.staged v.format.program (v.phBase i.val)
    touches p.format (referent p dyn index rel) (progs v p es i.val)=touches v.format (referent p dyn index rel) srcRow ∧
    (touches v.format (referent p dyn index rel) srcRow=true →
     permits p.format (referent p dyn index rel) (progs v p es i.val)=permits v.format (referent p dyn index rel) srcRow)
  word : rel<256^p.format.word
  fit : Patchelf.Research.ClassWrites.Fits p.format.dynamic (dyn.file.pos+index*p.format.dynamic.size) p.staged.size .value rel
  digits : let cell := repairSpan p.format dyn.file index
    ∀ i : Fin cell.len, p.staged[cell.pos+p.format.digit cell.len i]?=some ((rel >>> (8*i.val)).toUInt8)
  frame : Frame p m es (repairSpan p.format dyn.file index)
  pre : (repairSpan p.format dyn.file index).pos < p.cut

set_option maxHeartbeats 1000000 in
theorem repaired (v : View) (p : PlacementImage) (m : Move) (es : List Assignment) (hp : Profile p m es)
    (g : Geometry v p m es) {nameArea : Span} {dyn : ClassView.Section} {oldRows : Array Row} {index rel : Nat} {out : ByteArray}
    (ns : NameSource v p m es nameArea)
    (declaration : Selected v p es nameArea ".dynamic" dyn)
    (em : p.emit=.ok out) (rows : Array Row) (hr : RowProfile p m es dyn.file rows)
    (db : DebugSource v p m es dyn oldRows rows index rel) :
    (do repairMipsRldMap v p.staged (← view out) out)=.ok out := by
  let w := projected v p es
  rw [fresh v p m es hp g em]
  change repairMipsRldMap v p.staged w out=.ok out
  obtain ⟨b,hb,sz,_,_,windows⟩ := image p m es hp
  rw [em] at hb; cases hb
  obtain ⟨i,selected,cell⟩ := declaration.index
  have found := named_at v p m es hp g em nameArea ns ".dynamic" i selected cell
  rw [fresh v p m es hp g em] at found
  change w.section out ".dynamic"=.ok dyn at found
  have arch := congrFun (openedRecord p m es hp em _ _ _ g.header) Slot.machine
  have access := writable_eq v p.staged p m es hp g em (referent p dyn index rel) db.format db.count db.access
  have accepted := access.trans db.writable
  have ww : (v.writablePointer p.staged (referent p dyn index rel) && w.writablePointer out (referent p dyn index rel))=true := by
    rw [db.writable,accepted]; rfl
  apply Patchelf.Research.Growth.debugIdentity (before:=v) (v:=w) (source:=p.staged) (staged:=out)
    (old:=dyn) (dyn:=dyn) (oldRows:=oldRows) (rows:=rows) (index:=index) (rel:=rel) (k:=0x70000035) (arch.trans db.arch) db.sourceDyn db.rows db.active db.selected db.oldValue
    ww found (activeRows p m es hp em dyn.file rows hr) db.targetOrdinal rfl db.word
  · change Patchelf.Research.ClassWrites.Fits p.format.dynamic (dyn.file.pos+index*p.format.dynamic.size) out.size .value rel
    unfold Patchelf.Research.ClassWrites.Fits
    have ⟨len,bounds,value⟩ := db.fit
    exact ⟨len,by rw [sz]; omega,value⟩
  · let s := repairSpan p.format dyn.file index
    have orig : s.pos+s.len ≤ p.staged.size := db.fit.2.1
    have full : s.pos+s.len ≤ out.size := by omega
    have gate := windows _ db.frame
    have same : s.bytes out=s.bytes p.staged := by simpa only [Surfaced,physical,if_pos db.pre] using gate
    have eq := (ByteArray.extract_eq_extract_iff_getElem full orig).mp same
    change ∀ i<s.len, out[s.pos+p.format.digit s.len i]?=some ((rel >>> (8*i)).toUInt8)
    intro i hi
    have low : p.format.digit s.len i<s.len := by unfold Format.digit; split <;> omega
    have old := db.digits ⟨i,hi⟩
    change out[s.pos+p.format.digit s.len i]?=some ((rel >>> (8*i)).toUInt8)
    change p.staged[s.pos+p.format.digit s.len i]?=some ((rel >>> (8*i)).toUInt8) at old
    rw [getElem?_pos out (s.pos+p.format.digit s.len i) (by omega),eq _ low,←getElem?_pos p.staged (s.pos+p.format.digit s.len i) (by omega)]
    exact old
end Fields.Columns
#print axioms Fields.Columns.repaired
