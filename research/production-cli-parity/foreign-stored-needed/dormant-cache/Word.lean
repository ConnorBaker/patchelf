import Patchelf.Elf.ResolutionCache
open Patchelf.Elf Patchelf.Elf.ClassView

namespace DormantReview

private theorem read8 (x0 x1 x2 x3 x4 x5 x6 x7 : UInt8) :
    let f := Format.mk true false
    let b : ByteArray := ⟨#[x0,x1,x2,x3,x4,x5,x6,x7]⟩
    f.read b 0 8 = StoredNeeded.index f b := by
  simp [Format.read,Format.digit,StoredNeeded.index,StoredNeeded.digits,StoredNeeded.unword,
    Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,List.range'_succ]
  change (((((((x7.toNat*256+x6.toNat)*256+x5.toNat)*256+x4.toNat)*256+x3.toNat)*256+x2.toNat)*256+x1.toNat)*256+x0.toNat) = (x0.toNat+256*(x1.toNat+256*(x2.toNat+256*(x3.toNat+256*(x4.toNat+256*(x5.toNat+256*(x6.toNat+256*x7.toNat)))))))
  omega

private theorem read_encoded (value : Nat) (fits : value < 2^64) :
    let f := Format.mk true false
    f.read (StoredNeeded.encode f 8 value) 0 8 = value :=
  (read8 _ _ _ _ _ _ _ _).trans (StoredNeeded.index_encode (f := ⟨true,false⟩) (width := 8) (i := value) fits)

theorem emitted_scalar (src : ByteArray) (pos value : Nat) (reads : List Span)
    (fits : value < 2^64)
    (lic : StoredNeeded.Licensed src [(⟨pos,8⟩,StoredNeeded.encode ⟨true,false⟩ 8 value)] reads) :
    (Format.mk true false).read
      (StoredNeeded.emit src [(⟨pos,8⟩,StoredNeeded.encode ⟨true,false⟩ 8 value)]) pos 8 = value := by
  let f := Format.mk true false
  let dst := StoredNeeded.emit src [(⟨pos,8⟩,StoredNeeded.encode f 8 value)]
  have w := StoredNeeded.emit_word lic (List.mem_singleton_self _)
  change (dst.extract pos (pos+8)) = StoredNeeded.encode f 8 value at w
  have fit := (lic.1 _ (List.mem_singleton_self _)).1
  change pos+8 ≤ src.size at fit
  have byte (i : Nat) (hi : i < 8) : dst[pos+i]? = (dst.extract pos (pos+8))[i]? := by
    have inside : pos+i < dst.size := by simpa [dst] using (show pos+i < src.size by omega)
    have field : i < (dst.extract pos (pos+8)).size := by simp [ByteArray.size_extract,dst, Nat.min_eq_left fit]; omega
    rw [getElem?_pos dst (pos+i) inside, getElem?_pos (dst.extract pos (pos+8)) i field, ByteArray.getElem_extract]
  change f.read dst pos 8 = value
  rw [← read_encoded value fits,← w]
  simp [f,Format.read, Format.digit,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    List.range'_succ, ←byte]
end DormantReview
