import SoleForward
import RuntimeElection
open Patchelf Elf ClassView Fields
namespace Patchelf.Research.MipsGrowth.Sole
open DirectRelocations Fields.Columns
private theorem sampled (v : View) (b : ByteArray) (extent : Span) (rows : Rows)
    (header : view b=.ok v) (pages : v.i386Pages b=none)
    (ext : v.dynamicExtents b v.pht.pos=#[extent]) (length : extent.len≠0)
    (read : v.readDynamicExtent b none #[extent] "ambiguous runtime DYNAMIC"=.ok (extent.pos,rows))
    (seen : v.observeRelocationRows b none rows sample=.ok tables) :
    relocationViews b View.i386ProgramRoles sample=.ok (v.format,[tables]) := by
  unfold relocationViews
  simp [header,pages,ext,length,read,seen,bind,Except.bind,pure,Except.pure]

/-- Actual final production relocation guard from original observations and
source-planned insertion resources. The initial path scrub is composed through its original observer transport. -/
theorem retained (src : ByteArray) (v : View) (p : PlacementImage) (m : Move) (es : List Assignment)
    (hp : Profile p m es) (g : Geometry v p m es)
    (source : Resources v p m es rows)
    (coordinates : ∀ k ∈ tags, coord rows k=coord changed k)
    (header : view src=.ok v) (pages : v.i386Pages src=none)
    (oldExt : v.dynamicExtents src v.pht.pos=#[old]) (oldLength : old.len≠0)
    (oldRead : v.readDynamicExtent src none #[old] "ambiguous runtime DYNAMIC"=.ok (old.pos,rows))
    (seen : v.observeRelocationRows src none rows sample=.ok tables)
    (staged : v.observeRelocationRows src none rows sample=v.observeRelocationRows p.staged none rows sample)
    (machine : hdr p es .machine=8)
    (va : Nat) (d : Span) (i : Fin (projected v p es).segments.size)
    (mapping : SoleMapping (progs v p es) (projected v p es).segments.size (p.staged.size+p.advance) va d i)
    (declarations : plannedExtents v p es=#[⟨va,d.len⟩])
    (cells : RowProfile p m es d changed) :
    ∃ out, p.emit=.ok out ∧ view out=.ok (projected v p es) ∧
      relocationViews out View.i386ProgramRoles sample=.ok (v.format,[tables]) ∧
      retainRuntimeRelocations src out=.ok () := by
  obtain ⟨out,emit,fresh,observed⟩ := forward v p m es hp g source coordinates (staged ▸ seen)
  obtain ⟨ext,read⟩ := dynamic_election v p m es hp g emit va d changed i mapping declarations cells "ambiguous runtime DYNAMIC"
  let w := projected v p es
  have numeric : w.format.field out w.format.header 0 .machine=8 := by
    change p.format.field out p.format.header 0 .machine=8
    rw [openedRecord p m es hp emit _ _ _ g.header]
    exact machine
  have noPages : w.i386Pages out=none := by
    unfold View.i386Pages View.linuxI386
    simp only [numeric,show ((8 : Nat) == 3) = false from rfl,Bool.and_false,Bool.false_and]
    rfl
  have before := sampled v src old rows header pages oldExt oldLength oldRead seen
  rw [ext] at read
  have after := sampled w out ⟨va,d.len⟩ changed fresh noPages ext (by have h:=mapping.nonempty; simpa using Nat.ne_of_gt h) read observed
  change relocationViews out View.i386ProgramRoles sample=.ok (p.format,[tables]) at after
  rw [← source.format] at after
  exact ⟨out,emit,fresh,after,retain_eq_sample v.format tables before after⟩
end Patchelf.Research.MipsGrowth.Sole
#print axioms Patchelf.Research.MipsGrowth.Sole.retained
