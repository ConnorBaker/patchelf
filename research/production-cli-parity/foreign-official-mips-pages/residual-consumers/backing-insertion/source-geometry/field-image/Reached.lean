import SourceRefs
import Patchelf.Elf.ClassPathSlot
open Patchelf Elf ClassView
namespace Fields
def dynField (f : Format) (d : Span) (i : Nat) (k : Slot) := f.dynamic.locate k (d.pos+i*f.dynamic.size)
def sourceWord (p : PlacementImage) (es : List Assignment) (d : Span) (i : Nat) (k : Slot) :=
  readEdits p.staged p.format es (dynField p.format d i k)
def sourceTail (p : PlacementImage) (es : List Assignment) (d : Span) (n : Nat) :=
  ((Array.range (d.len/p.format.dynamic.size)).drop (n+1)).map
    fun i => (sourceWord p es d i .tag,sourceWord p es d i .value)

structure RowProfile (p : PlacementImage) (m : Move) (es : List Assignment) (d : Span) (rows : Array Row) : Prop where
  valid : d.pos+d.len ≤ p.staged.size+p.advance
  aligned : d.len%p.format.dynamic.size=0
  room : rows.size < d.len/p.format.dynamic.size
  words : ∀ i : Fin (d.len/p.format.dynamic.size), ∀ k ∈ [Slot.tag,.value], Query p m es (dynField p.format d i k)
  active : ∀ i : Fin rows.size, rows[i].1≠0 ∧ sourceWord p es d i.val .tag=rows[i].1 ∧ sourceWord p es d i.val .value=rows[i].2
  stop : sourceWord p es d rows.size .tag=0

/-- The source word assignments, the old table and the requested spelling
    entail both the active reference scan and all physical rows beyond its NULL. -/
theorem reopened (p : PlacementImage) (m : Move) (es : List Assignment) (hp : Profile p m es)
    (v : View) (dyn pool : ClassView.Section) (rows : Array Row) (hr : RowProfile p m es dyn.file rows)
    (fv : v.format=p.format) (pf : pool.file=m.file) (old text : ByteArray)
    (payload : m.payload=old++text.push 0) (safe : StringTable.NoNullBytes text)
    (active : sourceRefs old text rows=.ok refs)
    (dormant : sourceRefs old text (sourceTail p es dyn.file rows.size)=.ok names) :
    ∃ out, p.emit=.ok out ∧
      (do refStrings (pool.file.bytes out) (← v.format.rows out dyn.file))=.ok refs ∧
      mipsPathResidual v out dyn pool=.ok (sourceTail p es dyn.file rows.size,names) := by
  obtain ⟨out,emitted,size,stored,read,_⟩ := image p m es hp
  have each (i : Nat) (hi : i < dyn.file.len/p.format.dynamic.size) (k) (hk : k∈[Slot.tag,.value]) :
      p.format.field out p.format.dynamic (dyn.file.pos+i*p.format.dynamic.size) k=sourceWord p es dyn.file i k :=
    read _ (hr.words ⟨i,hi⟩ k hk)
  have decoded : p.format.rows out dyn.file=.ok rows :=
    decode_rows _ _ _ _ (by simpa [Span.within,size] using hr.valid) hr.aligned hr.room
      (fun i => ⟨(hr.active i).1,(each i.val (Nat.lt_trans i.isLt hr.room) _ (by simp)).trans (hr.active i).2.1,
        (each i.val (Nat.lt_trans i.isLt hr.room) _ (by simp)).trans (hr.active i).2.2⟩)
      ((each _ hr.room _ (by simp)).trans hr.stop)
  have namesOk : pool.file.bytes out=old++text.push 0 := pf ▸ stored.trans payload
  refine ⟨out,emitted,?_,?_⟩
  · rw [fv,decoded,namesOk]; exact source_refs old text rows safe active
  · unfold mipsPathResidual
    simp only [fv,decoded,bind,pure,Except.bind,Except.pure,namesOk]
    have tail : (((Array.range (dyn.file.len/p.format.dynamic.size)).drop (rows.size+1)).map fun i =>
      (p.format.field out p.format.dynamic (dyn.file.pos+i*p.format.dynamic.size) .tag,
       p.format.field out p.format.dynamic (dyn.file.pos+i*p.format.dynamic.size) .value)) =
      sourceTail p es dyn.file rows.size := by
      unfold sourceTail
      apply Array.map_congr_left
      intro i mem
      obtain ⟨k,hk,eq⟩ := Array.mem_extract_iff_getElem.mp mem
      have bound : i < dyn.file.len/p.format.dynamic.size := by
        rw [← eq,Array.getElem_range]
        simp only [Array.size_range,Nat.min_self] at hk
        omega
      exact Prod.ext (each _ bound _ (by simp)) (each _ bound _ (by simp))
    rw [tail,source_refs old text _ safe dormant]
end Fields
#print axioms Fields.reopened
