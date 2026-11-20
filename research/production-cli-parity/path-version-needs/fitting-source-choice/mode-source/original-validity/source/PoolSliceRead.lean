import CanonicalSections
import RewriteFrame
open Patchelf Patchelf.Elf ClassView StoredNeeded
namespace OriginalComparison.ModeImage

theorem slice_splice (valid : Licensed src ws []) (area : Span)
    (lo width n : Nat) (text : ByteArray) (ordered : lo+width ≤ area.len)
    (inside : area.pos+area.len ≤ src.size) (stop : n < width)
    (preLicensed : Licensed src ws [⟨area.pos,lo⟩])
    (postLicensed : Licensed src ws [⟨area.pos+lo+width,area.len-(lo+width)⟩])
    (body : (⟨area.pos+lo,width⟩,
      rewritePathRange ((Span.mk (area.pos+lo) width).bytes src) 0 n text) ∈ ws) :
    area.bytes (emit src ws) = rewritePathRange (area.bytes src) lo (lo+n) text := by
  let pre : Span := ⟨area.pos,lo⟩
  let bodySpan : Span := ⟨area.pos+lo,width⟩
  let post : Span := ⟨area.pos+lo+width,area.len-(lo+width)⟩
  have partition (b : ByteArray) : area.bytes b = pre.bytes b ++ bodySpan.bytes b ++ post.bytes b := by
    have p := ByteArray.extract_eq_extract_append_extract (a:=b) (i:=area.pos)
      (k:=area.pos+area.len) (area.pos+lo) (by omega) (by omega)
    have q := ByteArray.extract_eq_extract_append_extract (a:=b) (i:=area.pos+lo)
      (k:=area.pos+area.len) (area.pos+lo+width) (by omega) (by omega)
    rw [q] at p
    simpa only [Span.bytes,pre,bodySpan,post,show area.pos+lo+width+(area.len-(lo+width))=area.pos+area.len by omega,ByteArray.append_assoc] using p
  have preSize : (pre.bytes src).size = lo := by simp only [pre,Span.bytes,ByteArray.size_extract]; omega
  have bodySize : (bodySpan.bytes src).size = width := by simp only [bodySpan,Span.bytes,ByteArray.size_extract]; omega
  have preFrame := emit_read preLicensed (s:=pre) (by simp only [List.mem_singleton]; rfl)
  have postFrame := emit_read postLicensed (s:=post) (by simp only [List.mem_singleton]; rfl)
  have write := emit_word valid body
  rw [partition (emit src ws),preFrame,postFrame,write,partition src]
  have law := Research.PathRange.rewrite_append (pre.bytes src) (bodySpan.bytes src) (post.bytes src) text n
    (by omega : n < (bodySpan.bytes src).size)
  simpa only [preSize] using law.symm
end OriginalComparison.ModeImage
