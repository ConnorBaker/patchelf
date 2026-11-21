import FinishMeaning
import Tables
open Patchelf Elf ClassView Fields Fields.Columns
namespace Patchelf.Research.Growth
def SegmentRights (v : View) (p : PlacementImage) (m : Move) (es : List Assignment) :=
  ∀ i : Fin v.segments.size, keptKind v.segments[i].kind=true →
    ∃ new, (projected v p es).segments[i]?=some new ∧
      Frame p m es v.segments[i].file ∧ new.file=Surfaced p v.segments[i].file
theorem keptSegments (v : View) (p : PlacementImage) (m : Move) (es : List Assignment)
    (hp : Profile p m es) (em : p.emit=.ok out) (rights : SegmentRights v p m es) :
    Opaque v (projected v p es) p.staged out := by
  obtain ⟨actual,produced,_,_,_,frame⟩ := image p m es hp
  rw [em] at produced; cases produced
  intro i kept
  obtain ⟨new,atOrdinal,window,area⟩ := rights i kept
  exact ⟨new,atOrdinal,by rw [area,frame _ window]⟩

theorem noDebug (v w : View) (src out : ByteArray) (dyn : ClassView.Section) (rs : Array (Nat × Nat))
    (d : v.section src ".dynamic"=.ok dyn) (rows : w.format.rows src dyn.file=.ok rs)
    (absent : rs.any (fun (tag,_) => tag==0x70000035)=false) :
    repairMipsRldMap v src w out=.ok out := by
  by_cases arch : (w.format.field out w.format.header 0 .machine != 8)=true
  · simp only [repairMipsRldMap,arch,ite_true]; rfl
  · simp only [repairMipsRldMap,if_neg arch,d,rows,absent,Bool.not_false,ite_true,bind,Except.bind]; rfl
end Patchelf.Research.Growth
#print axioms Patchelf.Research.Growth.keptSegments
