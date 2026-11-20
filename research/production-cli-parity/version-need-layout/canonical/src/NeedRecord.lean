import Patchelf.Elf.Schemas

namespace Patchelf.Research.NeedRecord
open Elf Elf.Reader Elf.Writer

theorem aux_window {bs : ByteArray} {off : Nat} (a : Vernaux)
    (fit : off+16 ≤ bs.size) (win : bs.extract off (off+16) = a.write) :
    Decode.decodeVernaux bs off = a := by
  have eq := (Vernaux_write_decodeVernaux_extract bs off fit).trans win
  simpa only [Vernaux_decode_write] using congrArg (fun b => Decode.decodeVernaux b 0) eq

theorem aux_at (pre post : ByteArray) (a : Vernaux) :
    Decode.decodeVernaux (pre ++ a.write ++ post) pre.size = a := by
  apply aux_window a (by simp [ByteArray.size_append,Vernaux.write_size])
  rw [ByteArray.extract_append,ByteArray.extract_append_eq_right rfl (by rw [Vernaux.write_size])]
  simp [ByteArray.size_append,Vernaux.write_size]

@[simp] theorem header_size (n : Verneed) : n.writeHeader.size = 16 := by
  simp [Verneed.writeHeader,ByteArray.size_append]

private theorem field16 (pre post : ByteArray) (v : UInt16) :
    readU16 (pre ++ writeU16 v ++ post) pre.size = v := by
  rw [readU16_append_left _ _ _ (by simp [ByteArray.size_append])]
  simpa only [Nat.add_zero,readU16_writeU16] using readU16_append_right pre (writeU16 v) 0 (by simp)

private theorem field32 (pre post : ByteArray) (v : UInt32) :
    readU32 (pre ++ writeU32 v ++ post) pre.size = v := by
  rw [readU32_append_left _ _ _ (by simp [ByteArray.size_append])]
  simpa only [Nat.add_zero,readU32_writeU32] using readU32_append_right pre (writeU32 v) 0 (by simp)

theorem header_at (pre post : ByteArray) (n : Verneed) :
    Decode.decodeVerneed (pre ++ n.writeHeader ++ post) pre.size =
      {n with aux := Decode.decodeVernauxChain (pre ++ n.writeHeader ++ post) (pre.size+n.vn_aux.toNat) n.vn_cnt.toNat} := by
  let a := writeU16 n.vn_version
  let b := writeU16 n.vn_cnt
  let c := writeU32 n.vn_file
  let d := writeU32 n.vn_aux
  let e := writeU32 n.vn_next
  have h0 := field16 pre (b ++ c ++ d ++ e ++ post) n.vn_version
  have h2 := field16 (pre ++ a) (c ++ d ++ e ++ post) n.vn_cnt
  have h4 := field32 (pre ++ a ++ b) (d ++ e ++ post) n.vn_file
  have h8 := field32 (pre ++ a ++ b ++ c) (e ++ post) n.vn_aux
  have h12 := field32 (pre ++ a ++ b ++ c ++ d) post n.vn_next
  simp only [a,b,c,d,e,ByteArray.size_append,writeU16_size,writeU32_size,← ByteArray.append_assoc,
    Nat.add_assoc,Nat.reduceAdd] at h0 h2 h4 h8 h12
  simp only [Decode.decodeVerneed,Layout.VerneedField.byteOffset,Verneed.writeHeader,← ByteArray.append_assoc,
    Nat.add_zero,h0,h2,h4,h8,h12]
end Patchelf.Research.NeedRecord
#print axioms Patchelf.Research.NeedRecord.aux_at
#print axioms Patchelf.Research.NeedRecord.header_at
