import Patchelf.Elf.StoredNeeded
namespace Patchelf.Research.CopyBacking
open Elf.ClassView Elf.StoredNeeded

def copy (src : ByteArray) (fresh base width : Nat) : ByteArray :=
  src ++ ByteArray.mk (Array.replicate (fresh-src.size) 0) ++ src.extract base (base+width)

theorem copy_old (src : ByteArray) (s : Span) (fit : s.pos+s.len ≤ src.size) :
    s.bytes (copy src fresh base width) = s.bytes src := by
  simp [copy, Span.bytes, ByteArray.append_assoc, ByteArray.extract_append,
    Nat.sub_eq_zero_of_le fit, Nat.sub_eq_zero_of_le (show s.pos ≤ src.size by omega)]

theorem copy_range (src : ByteArray) (gap : src.size ≤ fresh) (inside : off+n ≤ width) :
    (Span.mk (fresh+off) n).bytes (copy src fresh base width) =
      (Span.mk (base+off) n).bytes src := by
  have size : (src ++ ByteArray.mk (Array.replicate (fresh-src.size) 0)).size = fresh := by
    rw [ByteArray.size_append]; change src.size + (Array.replicate (fresh-src.size) (0 : UInt8)).size = fresh
    rw [Array.size_replicate]; omega
  simp only [Span.bytes,copy,Nat.add_assoc,ByteArray.extract_append_size_add' size.symm,
    ByteArray.extract_extract,Nat.min_eq_left (Nat.add_le_add_left inside base)]

theorem emit_old (h : Licensed (copy src fresh base width) ws reads)
    (mem : s ∈ reads) (fit : s.pos+s.len ≤ src.size) :
    s.bytes (emit (copy src fresh base width) ws) = s.bytes src :=
  (emit_read h mem).trans (copy_old _ _ fit)

theorem emit_copy (h : Licensed (copy src fresh base width) ws reads)
    (mem : (⟨fresh+off,n⟩ : Span) ∈ reads) (gap : src.size ≤ fresh) (inside : off+n ≤ width) :
    (Span.mk (fresh+off) n).bytes (emit (copy src fresh base width) ws) =
      (Span.mk (base+off) n).bytes src :=
  (emit_read h mem).trans (copy_range _ gap inside)

-- For each proposed scalar word, the actual bytes are given directly by emit_word.
end Patchelf.Research.CopyBacking
