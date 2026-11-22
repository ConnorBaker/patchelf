import StageFresh
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image
namespace Moved
/-- The resources needed to interpret a finite rewrite. Its origin does not prescribe a placement. -/
structure Image (src : ByteArray) where
  before : PathNameSource
  clean : ByteArray
  combinedWords : Words
  original : pathNameSource src = .ok (some before)
  clean_eq : clean = emit src combinedWords

def Image.model (r : Image src) (f : Format) : Model :=
  ⟨src,r.combinedWords,src.size,0,⟨0,⟨0,0,⟨0,0⟩,0,0⟩,⟨0,0⟩,0,{}⟩,f⟩

theorem Image.modelOut (r : Image src) (f : Format) : (r.model f).out=r.clean := by
  rw [r.clean_eq]
  simp [model,Model.out,placed,installMoves,ByteArray.copySlice_eq_append,Id.run]
  change (emit src r.combinedWords).extract 0 src.size = _
  simpa only [emit_size] using (ByteArray.extract_zero_size (b := emit src r.combinedWords))

def Image.file (r : Image src) := Staged.file src r.combinedWords ⟨0,0⟩ {}

theorem Image.fileActual (r : Image src) : r.file=SourceReads.actual r.clean := by
  rw [r.clean_eq]
  apply Staged.file_eq
  simp [Span.bytes]

def Image.reopen (r : Image src) :
    E {t // pathNameSource r.clean=.ok (some t)} := do
  let m := r.model r.before.view.format
  let ⟨g⟩ ← m.enroll
  have parsed := m.parsed g
  return ← Staged.readNames r.file m.v m.format r.fileActual (r.modelOut _ ▸ parsed)
end Moved
