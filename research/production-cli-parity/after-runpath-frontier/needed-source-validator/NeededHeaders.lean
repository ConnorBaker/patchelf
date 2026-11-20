import DecodedFrame
import Reparse
import Patchelf.Elf.StoredNeeded

namespace Patchelf.Research.NeededValidation
open Elf Elf.Layout ClassView

def metadataSpans (h : ElfHeader) : List Span :=
  [⟨0,64⟩,⟨h.phoff.val,h.phnum.toNat*56⟩,⟨h.shoff.val,h.shnum.toNat*64⟩]

private theorem byteAt {a b : ByteArray} {pos len : Nat}
    (ha : pos+len ≤ a.size) (hb : pos+len ≤ b.size)
    (eq : a.extract pos (pos+len) = b.extract pos (pos+len)) (j : Nat) (hj : j < len) :
    Reader.readU8 a (pos+j) = Reader.readU8 b (pos+j) := by
  have q := (ByteArray.extract_eq_extract_iff_getElem ha hb).1 eq j hj
  simpa [Reader.readU8,show pos+j < a.size by omega,show pos+j < b.size by omega] using q

theorem header (room : StoredNeeded.Licensed src ws (metadataSpans h))
    (old : Parse.parseHeader src = .ok h) : Parse.parseHeader (StoredNeeded.emit src ws) = .ok h := by
  let s : Span := ⟨0,64⟩
  have mem : s ∈ metadataSpans h := by simp [s,metadataSpans]
  have fits : 0+64 ≤ src.size := (room.2 s mem).1
  have frame : ProductionRemoval.SlotFrame src (StoredNeeded.emit src ws) 64 src.size := by
    refine ⟨StoredNeeded.emit_size,?_⟩
    intro j hj outside
    have enough : 0+64 ≤ (StoredNeeded.emit src ws).size := by simpa using fits
    have slice : (StoredNeeded.emit src ws).extract 0 (0+64) = src.extract 0 (0+64) :=
      StoredNeeded.emit_read (s := s) room mem
    simpa only [Nat.zero_add] using byteAt enough fits slice j (by omega)
  exact (frame.parseHeader (Or.inl (by decide))).trans old

theorem headers (room : StoredNeeded.Licensed src ws (metadataSpans h)) :
    Decode.decodePhdrs (StoredNeeded.emit src ws) h.phoff.val h.phnum.toNat =
      Decode.decodePhdrs src h.phoff.val h.phnum.toNat ∧
    Decode.decodeShdrs (StoredNeeded.emit src ws) h.shoff.val h.shnum.toNat =
      Decode.decodeShdrs src h.shoff.val h.shnum.toNat := by
  let dst := StoredNeeded.emit src ws
  have size : dst.size = src.size := StoredNeeded.emit_size
  have window (s : Span) (mem : s ∈ metadataSpans h) (i : Nat) (hi : i < s.len) :
      Reader.readU8 dst (s.pos+i) = Reader.readU8 src (s.pos+i) :=
    byteAt (by rw [size]; exact (room.2 s mem).1) (room.2 s mem).1 (StoredNeeded.emit_read (s := s) room mem) i hi
  constructor
  · have mem : (⟨h.phoff.val,h.phnum.toNat*56⟩ : Span) ∈ metadataSpans h := by simp [metadataSpans]
    have byte := window _ mem
    dsimp only at byte
    change Decode.decodePhdrs dst _ _ = _
    apply Array.ext (by simp only [Decode.decodePhdrs_size])
    intro i hi _
    simp only [Decode.decodePhdrs_size] at hi
    simp only [Decode.decodePhdrs_getElem,Decode.decodePhdr,Reader.readU64,Reader.readU32,
      Nat.add_assoc,Nat.reduceAdd,Nat.add_zero]
    simp (disch := omega) only [byte]
  · have mem : (⟨h.shoff.val,h.shnum.toNat*64⟩ : Span) ∈ metadataSpans h := by simp [metadataSpans]
    have byte := window _ mem
    dsimp only at byte
    change Decode.decodeShdrs dst _ _ = _
    apply Array.ext (by simp only [Decode.decodeShdrs_size])
    intro i hi _
    simp only [Decode.decodeShdrs_size] at hi
    simp only [Decode.decodeShdrs_getElem,Decode.decodeShdr,Reader.readU64,Reader.readU32,
      Nat.add_assoc,Nat.reduceAdd,Nat.add_zero]
    simp (disch := omega) only [byte]

end Patchelf.Research.NeededValidation
