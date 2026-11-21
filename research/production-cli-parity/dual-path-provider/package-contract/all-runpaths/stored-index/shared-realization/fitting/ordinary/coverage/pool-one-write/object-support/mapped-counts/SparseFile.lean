import Acquire
import SingleSource
open Patchelf Elf ClassView I386Image StoredNeeded MappedPathSet PoolSource SingleSource
namespace SourceReads

def slice (q : Project src raw force) (s : Span) : ByteArray :=
  if s = q.p.area then copied q.p raw
  else if s.pos+s.len ≤ src.size ∧ ∀ w ∈ q.p.words, w.1.pos+w.2.size ≤ s.pos ∨ s.pos+s.len ≤ w.1.pos then s.bytes src
  else PoolIndex.window src q.p.words s

theorem slice_eq (q : Project src raw force) (s : Span) : slice q s = s.bytes (image q.p src) := by
  unfold slice; split
  next h => exact h ▸ q.first.wire.symm
  next => split
          next dis =>
            exact (emit_read (reads := [s]) ⟨q.first.license.1,by
              intro r hr; obtain rfl : r=s := by simpa using hr
              refine ⟨dis.1,?_⟩; intro w hw j lo hi
              have h := dis.2 w hw; have := j.isLt; omega⟩ (by simp)).symm
          next => exact PoolIndex.window_image .. 

def sparse (q : Project src raw force) : File :=
  ⟨src.size,slice q,PoolIndex.byte src q.p.words,
   fun f schema pos slot => (PoolIndex.sparseInput src q.p.words).scalar f (schema.locate slot pos),
   (PoolIndex.sparseInput src q.p.words).origin⟩

theorem sparse_eq (q : Project src raw force) : sparse q = actual (image q.p src) := by
  unfold sparse actual
  rw [funext (slice_eq q),funext (PoolIndex.byte_image src q.p.words),PoolIndex.sparse_eq]
  simp only [PoolIndex.actualInput, image,emit_size]
  rfl
end SourceReads
