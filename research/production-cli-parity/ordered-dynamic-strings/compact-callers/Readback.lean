import CompactPair
namespace Patchelf.Research.CompactPair
open Elf CLI

theorem copied_row (src : ByteArray) (off : Nat) (fits : off+32 ≤ src.size) :
    src.copySlice (off+16) src off 16 =
      Encoder.splice src off (src.extract (off+16) (off+32)) := by
  rw [Encoder.splice_eq, ByteArray.copySlice_eq_append]
  simp only [ByteArray.size_extract, ByteArray.size_data]
  have a : min (off+32) src.size - (off+16) = 16 := by omega
  rw [a, if_pos (by omega)]
  have c : min 16 (src.size-(off+16)) = 16 := by omega
  simp only [c]

theorem decode_splice (src w : ByteArray) (off : Nat)
    (sz : w.size = 16) (fits : off+16 ≤ src.size) :
    Decode.decodeDynEntry (Encoder.splice src off w) off = Decode.decodeDynEntry w 0 := by
  unfold Decode.decodeDynEntry
  have a := Reader.readU64_splice_at_off_inside src off w (by omega) off (by omega) (by omega)
  have b := Reader.readU64_splice_at_off_inside src off w (by omega) (off+8) (by omega) (by omega)
  simp only [Nat.add_zero] at *
  rw [a, b]
  simp only [Nat.sub_self, Nat.add_sub_cancel_left]

def adjusted (b : DynEntry) : DynEntry :=
  if b.tag.encode == 0x70000035 then ⟨b.tag,b.value+16⟩ else b

theorem value_patch (src : ByteArray) (off : Nat) (b : DynEntry) (v : UInt64)
    (fits : off+16 ≤ src.size) (row : Decode.decodeDynEntry src off = b) :
    Decode.decodeDynEntry (Encoder.splice src (off+8) (Writer.writeU64 v)) off = ⟨b.tag,v⟩ := by
  have sz : (Writer.writeU64 v).size = 8 := by simp
  have tag := congrArg DynEntry.tag row
  simp only [Decode.decodeDynEntry, Nat.add_zero] at tag ⊢
  rw [Reader.readU64_splice_disjoint src (off+8) (Writer.writeU64 v) (by omega)
    off (by omega) (Or.inl (by omega))]
  rw [Reader.readU64_splice_at_off_inside src (off+8) (Writer.writeU64 v) (by omega)
    (off+8) (by omega) (by omega)]
  simp only [Nat.sub_self, readU64_writeU64, tag]

theorem moved_read (src : ByteArray) (off : Nat) (b : DynEntry)
    (fits : off+32 ≤ src.size) (row : Decode.decodeDynEntry src (off+16) = b) :
    Decode.decodeDynEntry (moved src off b) off = adjusted b := by
  have wire := DynEntry_write_decodeDynEntry_extract src (off+16) (by omega)
  rw [row] at wire
  have copy := copied_row src off fits
  have endEq : off+16+16 = off+32 := by omega
  rw [endEq, ← wire] at copy
  have copied : Decode.decodeDynEntry (src.copySlice (off+16) src off 16) off = b := by
    rw [copy, decode_splice _ _ _ (by simp) (by omega), DynEntry_decode_write]
  have copiedSize : (src.copySlice (off+16) src off 16).size = src.size := by rw [copy]; simp
  unfold moved adjusted
  split
  · exact value_patch _ _ _ _ (by omega) copied
  · exact copied

theorem output_read (src : ByteArray) (off : Nat) (b : DynEntry)
    (fits : off+32 ≤ src.size) (row : Decode.decodeDynEntry src (off+16) = b) :
    Decode.decodeDynEntry (output src off b) off = adjusted b ∧
    Decode.decodeDynEntry (output src off b) (off+16) = ⟨.null,0⟩ ∧
    (output src off b).size = src.size := by
  have copySize : (src.copySlice (off+16) src off 16).size = src.size := by
    rw [copied_row src off fits]; simp
  have moveSize : (moved src off b).size = src.size := by
    unfold moved; split <;> simp_all
  have sz : (ByteArray.mk (Array.replicate 16 0)).size = 16 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [← moved_read src off b fits row]
    unfold output Decode.decodeDynEntry
    have word (k : Nat) (hk : k ≤ 8) :=
      Reader.readU64_splice_disjoint (moved src off b) (off+16)
        ⟨Array.replicate 16 0⟩ (by omega) (off+k) (by omega) (Or.inl (by omega))
    rw [word 0 (by decide), word 8 (by decide)]
  · unfold output
    rw [decode_splice _ _ _ sz (by omega)]
    rfl
  · unfold output
    simp [moveSize]

theorem output_rows (src : ByteArray) (off : Nat) (b : DynEntry)
    (fits : off+32 ≤ src.size) (row : Decode.decodeDynEntry src (off+16) = b)
    (live : b.tag ≠ .null) :
    Decode.decodeDynamic (output src off b) off 2 = #[adjusted b,⟨.null,0⟩] := by
  obtain ⟨first, term, _⟩ := output_read src off b fits row
  have tag : (adjusted b).tag = b.tag := by unfold adjusted; split <;> rfl
  cases h : b.tag <;>
    simp [Decode.decodeDynamic, Decode.decodeDynamicLoop, Layout.dynEntrySize, first, term, tag, h] at *

theorem source_readback (src : ByteArray) (e : ElfFile) (sec : Section)
    (a b : DynEntry) (drop : DynEntry → Except CliError Bool)
    (rows : e.dynamic = some #[a,b,⟨.null,0⟩])
    (hsection : e.dynamicIdx.bind (e.sections[·]?) = some sec)
    (aliveA : a.tag ≠ .null) (aliveB : b.tag ≠ .null)
    (remove : drop a = .ok true) (retain : drop b = .ok false)
    (fits : sec.offset.val+32 ≤ src.size)
    (wire : Decode.decodeDynEntry src (sec.offset.val+16) = b) :
    ∃ out, compactDynamicRows src e drop = .ok (.bytes out) ∧ out.size=src.size ∧
      Decode.decodeDynamic out sec.offset.val 2 = #[adjusted b,⟨.null,0⟩] := by
  exact ⟨output src sec.offset.val b,
    compact_three src e sec a b drop rows hsection aliveA aliveB remove retain,
    (output_read src sec.offset.val b fits wire).2.2,
    output_rows src sec.offset.val b fits wire aliveB⟩

end Patchelf.Research.CompactPair
