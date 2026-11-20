import RewriteSpan
import Patchelf.Elf.StoredNeeded

namespace Patchelf.Research.PathRange
open Elf Elf.ClassView Elf.StoredNeeded

private theorem copy_bytes (file patch : ByteArray) (pos : Nat) (fit : pos+patch.size ≤ file.size) :
    oneCopy file pos patch = file.extract 0 pos ++ patch ++ file.extract (pos+patch.size) file.size := by
  simp [oneCopy,ByteArray.copySlice_eq_append,Nat.min_eq_left (show patch.size ≤ file.size-pos by omega)]

private theorem pool_copy (file patch : ByteArray) (pool : Span) (ix : Nat)
    (backed : pool.pos+pool.len ≤ file.size) (inside : ix+patch.size ≤ pool.len) :
    let bytes := pool.bytes file
    pool.bytes (oneCopy file (pool.pos+ix) patch) =
      bytes.extract 0 ix ++ patch ++ bytes.extract (ix+patch.size) bytes.size := by
  rw [copy_bytes _ _ _ (by omega)]
  simp only [Span.bytes,ByteArray.extract_append,ByteArray.extract_extract,
    ByteArray.size_append,ByteArray.size_extract,Nat.zero_add, Nat.add_zero]
  have whole {a b : Nat} (start : a = 0) (bound : patch.size ≤ b) : patch.extract a b = patch := by
    subst a
    apply ByteArray.ext
    simp only [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le bound
  rw [whole (by omega) (by omega)]
  congr 2
  · rw [Nat.min_comm]
  · omega
  · omega
/-- The actual one-word emitter realizes exactly the pool-relative path rewrite. -/
theorem emit_pool (file new : ByteArray) (pool : Span) (ix n : Nat)
    (backed : pool.pos+pool.len ≤ file.size) (inside : ix+n < pool.len) :
    let slot := Span.mk (pool.pos+ix) (n+1)
    let patch := rewritePathRange (slot.bytes file) 0 n new
    pool.bytes (emit file [(slot,patch)]) =
      rewritePathRange (pool.bytes file) ix (ix+n) new := by
  let s := Span.mk (pool.pos+ix) (n+1)
  let patch := rewritePathRange (s.bytes file) 0 n new
  have original : (s.bytes file).size = n+1 := by
    simp only [Span.bytes,ByteArray.size_extract,s]; omega
  have size : patch.size = n+1 := (rewrite_size _ new n (by omega)).trans original
  change pool.bytes (oneCopy file (pool.pos+ix) patch) = _
  rw [pool_copy _ _ _ _ backed (by omega),size]
  simpa only [Nat.add_assoc] using (pool_frame file new pool ix n backed inside).1.symm

end Patchelf.Research.PathRange
