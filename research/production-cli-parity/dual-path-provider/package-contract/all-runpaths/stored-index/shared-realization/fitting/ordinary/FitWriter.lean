import Guarded
import Canonical
import RewriteSpan
open Patchelf Patchelf.Elf Patchelf.CLI ClassView StoredNeeded StoredRunpath RetagPackage
namespace PackageRpath.Fitting

theorem localized (b w : ByteArray) (start n : Nat) (room : start+n < b.size) :
    rewritePathRange b start (start+n) w =
      oneCopy b start (rewritePathRange ((Span.mk start (n+1)).bytes b) 0 n w) := by
  have body := (Research.PathRange.pool_frame b w ⟨0,b.size⟩ start n (by simp) room).1
  simp only [Span.bytes,Nat.zero_add,ByteArray.extract_zero_size] at body
  have size := Research.PathRange.rewrite_size (b.extract start (start+(n+1))) w n
    (by simp only [ByteArray.size_extract]; omega)
  simp only [ByteArray.size_extract] at size
  rw [body]
  simp only [Span.bytes,oneCopy,ByteArray.copySlice_eq_append,ByteArray.size_data,Nat.zero_add]
  have sz : min (start + (n + 1)) b.size - start = n+1 := by omega
  rw [sz] at size
  have whole := ByteArray.extract_zero_size (b := rewritePathRange (b.extract start (start+(n+1))) 0 n w)
  rw [size] at whole
  simp [size,Nat.min_eq_left (show n+1 ≤ b.size-start by omega),whole,Nat.add_assoc]

/-- Fold-right applies the tag word before the slot copy. The input license
    ensures that the tag has not altered the old slot given to the local writer. -/
theorem emittedAt (r : Rights src [] old linked) (w : ByteArray) (idx n : Nat)
    (room : r.pool.pos+idx+n < src.size)
    (tagFrame : Licensed src (Action.tagWords r.head r.rows) [⟨r.pool.pos+idx,n+1⟩]) :
    emit src (words r w idx n) =
      rewritePathRange (emit src (Action.tagWords r.head r.rows)) (r.pool.pos+idx) (r.pool.pos+idx+n) w := by
  rw [localized _ _ _ _ (by simpa using room)]
  have same := emit_read tagFrame (List.mem_singleton_self _)
  rw [same]; rfl
end PackageRpath.Fitting
