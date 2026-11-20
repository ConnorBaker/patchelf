import CanonicalSections
import RewriteFrame
open Patchelf Patchelf.Elf ClassView StoredNeeded
namespace OriginalComparison.ModeImage

theorem tail_splice (valid : Licensed src ws []) (area : Span)
    (lo n : Nat) (text : ByteArray) (ordered : lo ≤ area.len)
    (inside : area.pos+area.len ≤ src.size) (stop : n < area.len-lo)
    (preLicensed : Licensed src ws [⟨area.pos,lo⟩])
    (body : (⟨area.pos+lo,area.len-lo⟩,
      rewritePathRange ((Span.mk (area.pos+lo) (area.len-lo)).bytes src) 0 n text) ∈ ws) :
    area.bytes (emit src ws) = rewritePathRange (area.bytes src) lo (lo+n) text := by
  let pre : Span := ⟨area.pos,lo⟩
  let tail : Span := ⟨area.pos+lo,area.len-lo⟩
  have partition (b : ByteArray) : area.bytes b = pre.bytes b ++ tail.bytes b := by
    have hi : area.pos+lo ≤ area.pos+area.len := by omega
    have h := ByteArray.extract_eq_extract_append_extract (a:=b) (i:=area.pos)
      (k:=area.pos+area.len) (area.pos+lo) (by omega) hi
    simpa only [Span.bytes,pre,tail,show area.pos+lo+(area.len-lo)=area.pos+area.len by omega] using h
  have preSize : (pre.bytes src).size = lo := by simp only [pre,Span.bytes,ByteArray.size_extract]; omega
  have tailSize : (tail.bytes src).size = area.len-lo := by simp only [tail,Span.bytes,ByteArray.size_extract]; omega
  have frame := emit_read preLicensed (s:=pre) (by simp only [List.mem_singleton]; rfl)
  have write := emit_word valid body
  rw [partition (emit src ws),frame,write,partition src]
  have law := Research.PathRange.rewrite_append (pre.bytes src) (tail.bytes src) ByteArray.empty text n
    (by omega : n < (tail.bytes src).size)
  simpa only [ByteArray.append_empty,preSize] using law.symm
end OriginalComparison.ModeImage
