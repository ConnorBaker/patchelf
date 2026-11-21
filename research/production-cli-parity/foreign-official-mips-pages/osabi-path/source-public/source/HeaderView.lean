import HeaderWords
import HeaderEnroll
open Patchelf Elf ClassView StoredNeeded
namespace OsAbiCheck
set_option maxHeartbeats 1200000

private theorem header_start (f : Format) (slot : Slot) (other : slot≠.ident) :
    16 ≤ (f.header.locate slot 0).pos := by
  cases slot <;> cases h : f.wide <;>
    simp only [Format.header,Format.word,Schema.locate,h,ite_true] <;>
    first | contradiction | decide

theorem field_header (f : Format) (src : ByteArray) (code : UInt8) (fit : 7<src.size)
    (slot : Slot) (other : slot≠.ident) :
    f.field (src.set! 7 code) f.header 0 slot = f.field src f.header 0 slot := by
  apply Format.read_congr
  intro i hi
  rw [OsAbiCheck.assigned src code fit]
  have bounds := header_start f slot other
  rw [if_neg (by omega)]

private theorem identify_header (src : ByteArray) (code : UInt8) (fit : 7<src.size)
    (keep : Licensed src (words code) [⟨0,7⟩]) :
    identify (src.set! 7 code)=identify src := by
  have same := emit_read keep (by simp : (⟨0,7⟩:Span)∈[⟨0,7⟩])
  rw [emit_header src code fit] at same
  have magic : (src.set! 7 code).extract 0 4=src.extract 0 4 := by
    have z := congrArg (fun b : ByteArray => b.extract 0 4) same
    simpa [Span.bytes,ByteArray.extract_extract] using z
  unfold identify
  rw [magic,assigned src code fit 4,assigned src code fit 5,assigned src code fit 6]
  rfl

attribute [local irreducible] Format.field identify

theorem header_view (r : ModeVirtual.HeaderSource src []) (code : UInt8)
    (fit : 7<src.size)
    (identity : Licensed src (words code) [⟨0,7⟩])
    (programs : Licensed src (words code) [⟨r.h .phoff,r.h .phnum*r.h .phentsize⟩])
    (sections : Licensed src (words code) [⟨r.h .shoff,r.h .shnum*r.h .shentsize⟩]) :
    view (src.set! 7 code)=view src := by
  classical
  let b := src.set! 7 code
  let h := fun k => if k=.ident then r.f.field b r.f.header 0 .ident else r.h k
  let prog := fun i => r.f.field src r.f.program (r.h .phoff+i*r.h .phentsize)
  let sec := fun i => r.f.field src r.f.sectionTable (r.h .shoff+i*r.h .shentsize)
  have hs : b.size=src.size := by dsimp only [b]; rw [←emit_header src code fit]; exact emit_size
  have enc : identify b=.ok r.f := (identify_header src code fit identity).trans r.encoding
  have head : r.f.field b r.f.header 0=h := by
    funext k
    by_cases hk : k=.ident
    · subst k; simp [h]
    · simp only [h,if_neg hk]
      exact (field_header r.f src code fit k hk).trans (congrFun r.header k)
  have fits : Fields.Columns.HeaderFits r.f b.size h := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa only [hs] using r.fits.sizeFit
    · simpa [h] using r.fits.kind
    · simpa [h] using r.fits.ver
    · simpa [h] using r.fits.eh
    · simpa [h] using r.fits.ph
    · simpa [h] using r.fits.sh
    · simpa [h] using r.fits.names
    · simpa [h,hs] using r.fits.pht
    · simpa [h,hs] using r.fits.sht
  have ph := ModeVirtual.table_fields r.f r.f.program _ _ _ programs r.fits.pht r.fits.ph
  have sh := ModeVirtual.table_fields r.f r.f.sectionTable _ _ _ sections r.fits.sht r.fits.sh
  have target := Fields.Columns.view_columns b r.f h prog sec enc head fits
    (by simpa [h,b,prog,emit_header src code fit] using ph)
    (by simpa [h,b,sec,emit_header src code fit] using sh)
    (by simpa [h,hs] using r.inside)
    (by simpa [Fields.Columns.metadata,h] using r.names)
  have target' : view b=.ok r.model := by
    simpa [Fields.Columns.metadata,h,ModeVirtual.HeaderSource.model,prog,sec] using target
  exact target'.trans r.source.symm

end OsAbiCheck
