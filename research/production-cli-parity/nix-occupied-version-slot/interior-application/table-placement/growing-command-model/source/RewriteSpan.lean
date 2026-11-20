import RewriteFrame
import Patchelf.Elf.ClassView

namespace Patchelf.Research.PathRange
open Elf Elf.ClassView

/-- Restrict the pool-relative edit to the physically elected, NUL-inclusive spelling. -/
theorem pool_frame (file new : ByteArray) (pool : Span) (ix n : Nat)
    (backed : pool.pos + pool.len ≤ file.size) (inside : ix+n < pool.len) :
    let bytes := pool.bytes file
    let slot := (Span.mk (pool.pos+ix) (n+1)).bytes file
    let patch := rewritePathRange slot 0 n new
    let out := rewritePathRange bytes ix (ix+n) new
    out = bytes.extract 0 ix ++ patch ++ bytes.extract (ix+n+1) bytes.size ∧
      out.extract ix (ix+n+1) = patch := by
  let b := pool.bytes file
  let pre := b.extract 0 ix
  let slot := b.extract ix (ix+n+1)
  let post := b.extract (ix+n+1) b.size
  have sz : b.size = pool.len := by simp [b,Span.bytes,Nat.min_eq_left backed]
  have ps : pre.size = ix := by simp [pre,sz,Nat.min_eq_left (show ix ≤ pool.len by omega)]
  have ss : slot.size = n+1 := by
    simp only [slot,ByteArray.size_extract,sz]; omega
  have decomp : pre ++ slot ++ post = b := by
    simp only [pre,slot,post,ByteArray.extract_append_extract]
    simp [Nat.max_eq_right (show ix+n+1 ≤ b.size by omega),Nat.max_eq_right (show ix ≤ ix+n+1 by omega)]
  have localEq : slot = (Span.mk (pool.pos+ix) (n+1)).bytes file := by
    simp only [slot,b,Span.bytes,ByteArray.extract_extract]
    congr 1 <;> omega
  have e := rewrite_append pre slot post new n (by omega)
  rw [ps,decomp] at e
  change rewritePathRange b ix (ix+n) new = _ ∧ _
  rw [← localEq]
  refine ⟨e,?_⟩
  rw [e]
  let patch := rewritePathRange slot 0 n new
  have patchSize : patch.size = n+1 := (rewrite_size slot new n (by omega)).trans ss
  change ((pre ++ patch ++ post).extract ix (ix+n+1)) = patch
  rw [ByteArray.extract_append,ByteArray.extract_append_eq_right ps.symm (by omega)]
  simp [ByteArray.size_append,ps,patchSize,Nat.add_assoc]

end Patchelf.Research.PathRange
