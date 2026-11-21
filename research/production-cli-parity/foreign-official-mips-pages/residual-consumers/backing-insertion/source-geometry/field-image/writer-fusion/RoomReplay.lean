import Fusion
import RoomSource
open Patchelf Elf ClassView
open Patchelf.Research.ClassWrites
open Patchelf.Research.Growth
namespace Patchelf.Research.FieldFusion

def Replays (f : Format) (source start : ByteArray) (x : PlacementWrites × ByteArray) : Prop :=
  x.1.apply f source start = .ok x.2 ∧ x.1.size = x.2.size ∧ x.2.size = source.size

def pairedWord (f : Format) (x : PlacementWrites × ByteArray)
    (schema : Schema) (base : Nat) (slot : Slot) (value : Nat) :
    Except String (PlacementWrites × ByteArray) := do
  let p ← x.1.word schema base slot value
  let b ← f.put x.2 schema base slot value
  return (p,b)

theorem paired_word (f : Format) (source start : ByteArray) (x : PlacementWrites × ByteArray)
    (schema : Schema) (base : Nat) (slot : Slot) (value : Nat)
    (h : Replays f source start x) (fit : Fits schema base source.size slot value) :
    ∃ y, pairedWord f x schema base slot value = .ok y ∧ Replays f source start y := by
  obtain ⟨run,size,originalSize⟩ := h
  have fit' : Fits schema base x.2.size slot value := originalSize ▸ fit
  obtain ⟨out,written,outSize,_⟩ := scalarFrame f x.2 schema base slot value fit'
  have guard : ((schema.locate slot base).len > 0 &&
      (schema.locate slot base).within x.1.size && value < 256^(schema.locate slot base).len) = true := by
    simpa [Fits,Span.within,size,and_assoc] using fit'
  let next : PlacementWrites := {x.1 with writes := x.1.writes.push (.word schema base slot value)}
  have recorded : x.1.word schema base slot value = .ok next := by
    simp only [PlacementWrites.word,guard,↓reduceIte,pure_bind]
    rfl
  have replay := word_step x.1 f source start x.2 schema base slot value run size
  rw [recorded,written] at replay
  refine ⟨(next,out),?_,?_,?_,?_⟩
  · rw [pairedWord,recorded,written]; rfl
  · exact replay
  · exact (size.trans outSize.symm)
  · exact outSize.trans originalSize

theorem room_replay (v : View) (source start : ByteArray) (area : Span) (page : Nat)
    (keep : Nat → Prop) (resources : FitsGeometry v source area page keep)
    (x : PlacementWrites × ByteArray) (initial : Replays v.format source start x) :
    ∃ y, roomFields v source x area page (pairedWord v.format) =
        .ok (advance v source area page,y) ∧ Replays v.format source start y := by
  apply room_source v source area page keep resources (pairedWord v.format)
    (Replays v.format source start) x initial
  intro schema base slot value acc h fit _
  exact paired_word v.format source start acc schema base slot value h fit

theorem room_from_source (v : View) (source : ByteArray) (area : Span) (page : Nat)
    (keep : Nat → Prop) (resources : FitsGeometry v source area page keep) :
    ∃ y, roomFields v source ((⟨source.size,#[]⟩ : PlacementWrites),source) area page
        (pairedWord v.format) = .ok (advance v source area page,y) ∧
      Replays v.format source source y := by
  apply room_replay v source source area page keep resources
  exact ⟨rfl,rfl,rfl⟩

#print axioms room_from_source
end Patchelf.Research.FieldFusion
