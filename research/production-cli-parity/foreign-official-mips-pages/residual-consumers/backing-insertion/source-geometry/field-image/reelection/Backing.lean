import Mapping
open Patchelf Elf ClassView Fields
namespace Fields.Columns

theorem openedRecord (p : PlacementImage) (m : Move) (es : List Assignment) (hp : Profile p m es)
    (em : p.emit=.ok out) (s : Schema) (old new_ : Nat) (r : RecordAt p m es s old new_) :
    p.format.field out s new_=cols p es s old := by
  funext k
  obtain ⟨h,base⟩ := r k
  unfold Format.field
  rw [base]
  exact column p m es hp em _ h

theorem phtFields (v : View) (p : PlacementImage) (m : Move) (es : List Assignment) (hp : Profile p m es)
    (g : Geometry v p m es) (em : p.emit=.ok out) (i : Fin (projected v p es).segments.size) :
    (projected v p es).format.field out (projected v p es).format.program ((projected v p es).phBase i.val)=progs v p es i.val := by
  have hn : (projected v p es).segments.size=hdr p es .phnum := by simp [projected,metadata,tabulate]
  have fields := openedRecord p m es hp em _ _ _ (g.ph ⟨i.val,Nat.lt_of_lt_of_eq i.isLt hn⟩)
  change p.format.field out p.format.program (hdr p es .phoff+i.val*p.format.program.size)=_
  simpa only [g.fits.ph] using fields

theorem sourceBacking (v : View) (p : PlacementImage) (m : Move) (es : List Assignment) (hp : Profile p m es)
    (g : Geometry v p m es) (em : p.emit=.ok out) (va : Nat) (area : Span) (i : Fin (projected v p es).segments.size)
    (source : SoleMapping (progs v p es) (projected v p es).segments.size (p.staged.size+p.advance) va area i) :
    (projected v p es).backing out va area.len=.ok area := by
  obtain ⟨b,hb,size,_,_,_⟩ := image p m es hp
  rw [em] at hb; cases hb
  let w := projected v p es
  have cols := phtFields v p m es hp g em
  apply selected_mapping w out va area i
  constructor
  · exact source.nonempty
  · rw [size]; exact source.inside
  · rw [cols i]; exact source.kind
  · rw [cols i]; exact source.starts
  · rw [cols i]; exact source.ends
  · rw [cols i]; exact source.origin
  · intro j diff; rw [cols j]; exact source.others j diff
end Fields.Columns
#print axioms Fields.Columns.sourceBacking
