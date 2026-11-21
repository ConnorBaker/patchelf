import Acquire
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image
namespace Staged

theorem unchanged (src : ByteArray) (ws : Words) (s : Span) (fit : s.pos+s.len≤src.size)
    (dis : ∀ w ∈ ws, w.1.pos+w.2.size ≤ s.pos ∨ s.pos+s.len ≤ w.1.pos) :
    s.bytes (emit src ws)=s.bytes src := by
  apply (ByteArray.extract_eq_extract_iff_getElem (by simpa using fit) fit).2
  intro i hi
  have none : assigned ws (s.pos+i)=none := by
    apply List.findSome?_eq_none_iff.mpr
    intro ⟨area,b⟩ member
    have outside := dis (area,b) member
    dsimp only at outside ⊢
    split
    · exact getElem?_neg b _ (by omega)
    · rfl
  have loc : s.pos+i < src.size := by omega
  have val := PoolIndex.byte_image src ws (s.pos+i)
  simpa [PoolIndex.byte,none,getElem?_pos src (s.pos+i) loc,
    getElem?_pos (emit src ws) (s.pos+i) (by simpa using loc)] using val.symm

/-- Whole assigned payload, unchanged sparse windows and original assigned bytes
supply the same reads as the actual image on either of the mover's schedules. -/
def window (src : ByteArray) (ws : Words) (area : Span) (payload : ByteArray) (s : Span) :=
  if s=area then payload
  else if s.pos+s.len ≤ src.size ∧ ∀ w ∈ ws, w.1.pos+w.2.size ≤ s.pos ∨ s.pos+s.len ≤ w.1.pos then s.bytes src
  else PoolIndex.window src ws s

theorem window_eq (wire : area.bytes (emit src ws)=payload) (s : Span) :
    window src ws area payload s = s.bytes (emit src ws) := by
  unfold window
  split
  · next h => exact h ▸ wire.symm
  · split
    · next h => exact (unchanged src ws s h.1 h.2).symm
    · exact PoolIndex.window_image ..

def file (src : ByteArray) (ws : Words) (area : Span) (payload : ByteArray) : SourceReads.File :=
  ⟨src.size,window src ws area payload,PoolIndex.byte src ws,
   fun f schema base slot => (PoolIndex.sparseInput src ws).scalar f (schema.locate slot base),
   (PoolIndex.sparseInput src ws).origin⟩

theorem file_eq (wire : area.bytes (emit src ws)=payload) :
    file src ws area payload = SourceReads.actual (emit src ws) := by
  unfold file SourceReads.actual
  rw [funext (window_eq wire),funext (PoolIndex.byte_image src ws),PoolIndex.sparse_eq]
  simp only [PoolIndex.actualInput,emit_size]
  rfl
end Staged
