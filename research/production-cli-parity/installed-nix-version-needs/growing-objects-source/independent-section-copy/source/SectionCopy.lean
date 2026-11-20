import ObjectPairs
import RestoredRuntime
open Patchelf.Elf ClassView Encoder
open FixedOrigin.Version Patchelf.Research.MappedWire
namespace FixedOrigin.Objects

/-- A retained section's original bytes, not a predicted object observation. -/
structure SectionCopy (src dst : ByteArray) (old fresh : Span) where
  bytes : old.bytes src = fresh.bytes dst

 theorem slice_bytes (src : ByteArray) (whole : Span) (offset width : Nat)
    (fits : offset+width ≤ whole.len) :
    (⟨whole.pos+offset,width⟩ : Span).bytes src =
      (whole.bytes src).extract offset (offset+width) := by
  simp only [Span.bytes,ByteArray.extract_extract]
  congr 1
  omega

 theorem SectionCopy.slice (c : SectionCopy src dst old fresh)
    (left : offset+width ≤ old.len) (right : offset+width ≤ fresh.len) :
    (⟨old.pos+offset,width⟩ : Span).bytes src =
      (⟨fresh.pos+offset,width⟩ : Span).bytes dst := by
  rw [slice_bytes src old offset width left,slice_bytes dst fresh offset width right,c.bytes]

 def sectionCopy (src : ByteArray) (t : ElfFile) (old : Span)
    (i : Fin t.sections.size) : Except String
      (PLift (old.bytes src = t.sections[i].writeContent)) :=
  ensure (old.bytes src = t.sections[i].writeContent) "changed retained section content"

 theorem copy_encoded (m : PlannedView t) (w : SectionWindow t fresh data)
    (same : old.bytes src = data) : SectionCopy src (encodeBody t) old fresh :=
  ⟨same.trans (w.exact m.coherent m.apart).2.symm⟩

 theorem copy_filled (m : PlannedView t) (w : SectionWindow t fresh data)
    (same : old.bytes src = data) (r : FileTrailer.Interval)
    (ordered : r.start ≤ r.stop) (oldFit : r.stop ≤ src.size) (clear : Clear t r) :
    SectionCopy src (src.copySlice r.start (encodeBody t) r.start (r.stop-r.start)) old fresh :=
  ⟨same.trans (restored_window m src r ordered oldFit clear w).2.symm⟩

 theorem runtime_at_file (v : View) (bs : ByteArray) (layers : List LoadPages)
    (memory file : Span) (origin : pageOrigin layers memory = some file.pos)
    (width : memory.len = file.len) (fits : file.pos+file.len ≤ bs.size) :
    v.runtimeBytes (some layers) bs memory.pos memory.len = .ok (file.bytes bs) := by
  have root : v.runtimeOrigin (some layers) bs memory.pos memory.len = .ok file := by
    have shape : (⟨memory.pos,memory.len⟩ : Span) = memory := by cases memory; rfl
    simp only [View.runtimeOrigin,shape,origin]
    simp [need,width,fits,pure,Except.pure,bind,Except.bind]
  simp [View.runtimeBytes,root,pure,Except.pure]

 theorem payload_at_file (v : View) (bs : ByteArray) (layers : List LoadPages)
    (memory file : Span) (zero : zeroShortcut layers memory = false)
    (origin : pageOrigin layers memory = some file.pos)
    (width : memory.len = file.len) (fits : file.pos+file.len ≤ bs.size) :
    objectPayload v bs layers memory =
      .ok (file.len,if (file.bytes bs).data.all (· == 0) then none else some (file.bytes bs)) := by
  rw [payload_shortcut,if_neg (by simp [zero]),runtime_at_file v bs layers memory file origin width fits]
  simp [width,Functor.map,Except.map]
end FixedOrigin.Objects
#print axioms FixedOrigin.Objects.copy_filled
