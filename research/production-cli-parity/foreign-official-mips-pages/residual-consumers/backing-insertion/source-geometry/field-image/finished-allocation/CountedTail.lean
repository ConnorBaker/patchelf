import Runtime
import Linked
open Patchelf Elf ClassView Fields Fields.Columns
namespace Patchelf.Research.Growth
theorem countedTail (v : View) (p : PlacementImage) (m : Move) (es : List Assignment)
    (hp : Profile p m es) (g : Geometry v p m es) (em : p.emit=.ok out)
    (ns : NameSource v p m es nameArea) (dy : Selected v p es nameArea ".dynamic" dyn)
    (st : Selected v p es nameArea ".dynstr" pool) (file : pool.file=m.file)
    (rows : Array Row) (hr : RowProfile p m es dyn.file rows)
    (names : Array Ref) (source : refStrings m.payload (sourceTail p es dyn.file rows.size)=.ok names) :
    (do let w ← view out; mipsPathResidual w out (← w.section out ".dynamic") (← w.section out ".dynstr")) =
      .ok (sourceTail p es dyn.file rows.size,names) := by
  let w := projected v p es
  have opened := fresh v p m es hp g em
  obtain ⟨i,sel,ord⟩ := dy.index
  have d := named_at v p m es hp g em nameArea ns ".dynamic" i sel ord
  obtain ⟨j,sel',ord'⟩ := st.index
  have s := named_at v p m es hp g em nameArea ns ".dynstr" j sel' ord'
  rw [opened] at d s ⊢
  change w.section out ".dynamic"=.ok dyn at d
  change w.section out ".dynstr"=.ok pool at s
  change (do mipsPathResidual w out (← w.section out ".dynamic") (← w.section out ".dynstr"))=_
  rw [d,s]
  obtain ⟨_,em',_,stored,read,_⟩ := image p m es hp
  rw [em] at em'; cases em'
  have each (i : Nat) (hi : i < dyn.file.len/p.format.dynamic.size) (k) (hk : k∈[Slot.tag,.value]) :
      p.format.field out p.format.dynamic (dyn.file.pos+i*p.format.dynamic.size) k=sourceWord p es dyn.file i k :=
    read _ (hr.words ⟨i,hi⟩ k hk)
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
  change mipsPathResidual w out dyn pool=_
  unfold mipsPathResidual
  change (do let rs ← p.format.rows out dyn.file
             let tailRows := (((Array.range (dyn.file.len/p.format.dynamic.size)).drop (rs.size+1)).map fun i =>
               (p.format.field out p.format.dynamic (dyn.file.pos+i*p.format.dynamic.size) .tag,
                p.format.field out p.format.dynamic (dyn.file.pos+i*p.format.dynamic.size) .value))
             pure (tailRows, ← refStrings (pool.file.bytes out) tailRows))=_
  simp only [activeRows p m es hp em dyn.file rows hr,bind,Except.bind,tail,file,stored,source,pure,Except.pure]
end Patchelf.Research.Growth
#print axioms Patchelf.Research.Growth.countedTail
