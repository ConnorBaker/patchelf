import NamePredicate
import Patchelf.Elf.Splice
open Patchelf.Elf Reader Writer
namespace RetagName

/-- The tag fits, and its old decoded little-endian value really is RUNPATH.
    The section window may overlap the word and may also be clipped at EOF. -/
theorem retag_lookup (src key : ByteArray) (pos off len i : Nat)
    (fits : pos+8 ≤ src.size) (old : readU64 src pos = 29)
    (a : (29 : UInt8) ∉ key.data) (b : (15 : UInt8) ∉ key.data) :
    (Decode.decodeStringTable src off len).lookup i = some key ↔
    (Decode.decodeStringTable (Encoder.splice src pos (writeU64 15)) off len).lookup i = some key := by
  let out := Encoder.splice src pos (writeU64 15)
  change (StringTable.mk (src.extract off (off+len))).lookup i = _ ↔
    (StringTable.mk (out.extract off (off+len))).lookup i = _
  have os : out.size = src.size := Encoder.splice_size ..
  apply lookup_iff (by simp [out, ByteArray.size_extract]) a b
  intro j
  by_cases hj : j < (src.extract off (off+len)).size
  · have jf : j < (out.extract off (off+len)).size := by simpa [os,ByteArray.size_extract] using hj
    have inside : off+j < src.size := by simp only [ByteArray.size_extract] at hj; omega
    rw [getElem?_pos (src.extract off (off+len)) j hj,getElem?_pos (out.extract off (off+len)) j jf,ByteArray.getElem_extract,ByteArray.getElem_extract,
      ←readU8_eq_getElem _ _ inside,←readU8_eq_getElem _ _ (by omega)]
    simp only [Option.some.injEq]
    by_cases hit : pos ≤ off+j ∧ off+j < pos+8
    · let k : Fin 8 := ⟨off+j-pos,by omega⟩
      have orig := readU64_lane src pos k
      rw [old,show pos+k.val=off+j by dsimp [k]; omega] at orig
      have fresh := readU8_splice_at_off_inside src pos (writeU64 15) (by simpa) (off+j) hit.1 (by simpa using hit.2)
      rw [show readU8 out (off+j)=_ from fresh,←orig]
      exact (by decide : ∀ n : Fin 8, readU8 (writeU64 15) n =
        (((29 : UInt64) >>> (8*n.val.toUInt64)) &&& 255).toUInt8 ∨
        (((29 : UInt64) >>> (8*n.val.toUInt64)) &&& 255).toUInt8 = 29 ∧ readU8 (writeU64 15) n = 15) k
    · exact Or.inl (readU8_splice_disjoint src pos _ (by simpa) _ inside (by simp; omega))
  · left
    rw [getElem?_neg (src.extract off (off+len)) j hj,getElem?_neg (out.extract off (off+len)) j (by simpa [ByteArray.size_extract,os] using hj)]
end RetagName
