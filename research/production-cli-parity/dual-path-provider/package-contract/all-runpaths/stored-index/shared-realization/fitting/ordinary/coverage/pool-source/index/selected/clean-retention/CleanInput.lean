import MovedCleanup
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image
namespace Moved
def Result.model (r : Result src raw) (f : Format) : Model :=
  ⟨src,r.combinedWords,src.size,0,⟨0,⟨0,0,⟨0,0⟩,0,0⟩,⟨0,0⟩,0,{}⟩,f⟩

theorem Result.modelOut (r : Result src raw) (f : Format) : (r.model f).out=r.clean := by
  rw [r.clean_eq]
  simp [model,Model.out,placed,installMoves,ByteArray.copySlice_eq_append,Id.run]
  change (emit src r.combinedWords).extract 0 src.size = _
  simpa only [emit_size] using (ByteArray.extract_zero_size (b := emit src r.combinedWords))

def Result.file (r : Result src raw) := Staged.file src r.combinedWords ⟨0,0⟩ {}

theorem Result.fileActual (r : Result src raw) : r.file=SourceReads.actual r.clean := by
  rw [r.clean_eq]
  apply Staged.file_eq
  simp [Span.bytes]

def Result.reopen (r : Result src raw) :
    E {t // pathNameSource r.clean=.ok (some t)} := do
  let m := r.model r.before.view.format
  let ⟨g⟩ ← m.enroll
  have parsed := m.parsed g
  return ← Staged.readNames r.file m.v m.format r.fileActual (r.modelOut _ ▸ parsed)
end Moved
