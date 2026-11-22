import CleanInput
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image
namespace Moved.Requested
attribute [local instance] byteArrayLawfulBEq

def trailer (r : Moved.Result src raw) (e : ElfFile) : E (PLift
    ((r.clean.size == src.size && r.clean.extract (FileTrailer.split src e).body.size r.clean.size ==
      src.extract (FileTrailer.split src e).body.size src.size) = true)) := do
  let body := (FileTrailer.split src e).body.size
  let ⟨fit⟩ ← demand (body ≤ src.size) "source ELF body beyond inputs"
  let ⟨before⟩ ← demand (∀ w ∈ r.combinedWords, w.1.pos+w.2.size ≤ body) "assignment touches file trailer"
  have kept := Staged.unchanged src r.combinedWords ⟨body,src.size-body⟩ (by dsimp;omega)
    (fun w member => Or.inl (before w member))
  have size : r.clean.size=src.size := by rw [r.clean_eq,emit_size]
  have same : r.clean.extract body src.size = src.extract body src.size := by
    rw [r.clean_eq]
    simpa only [Span.bytes,show body+(src.size-body)=src.size by omega] using kept
  return ⟨by simp only [size,beq_self_eq_true,Bool.true_and];exact beq_iff_eq.mpr same⟩
end Moved.Requested
