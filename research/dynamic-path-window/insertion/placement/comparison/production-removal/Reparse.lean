import Patchelf.CLI.Flags
namespace Patchelf.Research.ProductionRemoval
open Elf

/-- Equal in-bounds reads outside the replacement interval, on a fixed-length file. -/
structure SlotFrame (src dst : ByteArray) (atOff width : Nat) : Prop where
  size : dst.size = src.size
  read : ∀ r, r < src.size → (r < atOff ∨ atOff+width ≤ r) →
    Reader.readU8 dst r = Reader.readU8 src r

def Apart (a n b m : Nat) := a+n ≤ b ∨ b+m ≤ a

private theorem SlotFrame.window (f : SlotFrame a b p w) (bound : off+len ≤ a.size)
    (sep : Apart off len p w) : b.extract off (off+len) = a.extract off (off+len) := by
  apply ByteArray.ext_getElem
  · simp [ByteArray.size_extract, f.size]
  · intro i hb ha
    rw [ByteArray.getElem_extract,ByteArray.getElem_extract]
    have hi : i<len := by simp [ByteArray.size_extract] at ha; omega
    have inside : off+i<a.size := by omega
    have eq := f.read (off+i) inside (by unfold Apart at sep; omega)
    simpa only [Reader.readU8_eq_getElem _ _ inside,
      Reader.readU8_eq_getElem _ _ (by simpa only [f.size] using inside : off+i<b.size)] using eq

/-- Replay the actual production header validator (including its bounds checks)
from its complete source support, preserving both successful and failing parses. -/
theorem SlotFrame.parseHeader (f : SlotFrame src dst p w) (sep : Apart 0 64 p w) :
    Parse.parseHeader dst = Parse.parseHeader src := by
  have size := f.size
  by_cases small : src.size < 64
  · simp only [Parse.parseHeader, Layout.ehdrSize, size, dif_pos small]
  · have enough : 0+64 ≤ src.size := by omega
    have same := f.window enough sep
    have hdr : ∀ hd hs, Decode.decodeHeader dst 0 hd = Decode.decodeHeader src 0 hs := by
      intro hd hs
      rw [decodeHeader_eq_slice dst 0 hd,decodeHeader_eq_slice src 0 hs]
      congr
    have byte (i : Nat) (h : i<64) := f.read i (by omega)
      (by unfold Apart at sep; omega)
    simp only [Parse.parseHeader, Layout.ehdrSize,
      dif_neg (show ¬ dst.size < 64 by omega), dif_neg small]
    simp only [Decode.decodeIdent,Layout.EI_CLASS,Layout.EI_DATA,Nat.zero_add,Nat.add_zero,
      byte 0 (by decide),byte 1 (by decide),byte 2 (by decide),byte 3 (by decide),
      byte 4 (by decide),byte 5 (by decide),hdr _ enough,size]

theorem SlotFrame.programs (f : SlotFrame src dst p w) (bound : off+num*56≤src.size)
    (sep : Apart off (num*56) p w) :
    Decode.decodePhdrs dst off num = Decode.decodePhdrs src off num := by
  apply Array.ext (by simp only [Decode.decodePhdrs_size])
  intro i hi _
  rw [Decode.decodePhdrs_size] at hi
  have room : off+i*56+56≤src.size := by omega
  have eq := f.window room (by unfold Apart at *; omega)
  rw [Decode.decodePhdrs_getElem, Decode.decodePhdrs_getElem,
    decodePhdr_eq_slice dst _ (by simpa only [f.size] using room),
    decodePhdr_eq_slice src _ room, eq]

theorem SlotFrame.sections (f : SlotFrame src dst p w) (bound : off+num*64≤src.size)
    (sep : Apart off (num*64) p w) :
    Decode.decodeShdrs dst off num = Decode.decodeShdrs src off num := by
  apply Array.ext (by simp only [Decode.decodeShdrs_size])
  intro i hi _
  rw [Decode.decodeShdrs_size] at hi
  have room : off+i*64+64≤src.size := by omega
  have eq := f.window room (by unfold Apart at *; omega)
  rw [Decode.decodeShdrs_getElem, Decode.decodeShdrs_getElem,
    decodeShdr_eq_slice dst _ (by simpa only [f.size] using room),
    decodeShdr_eq_slice src _ room, eq]

theorem table_bounds (parsed : Parse.parseHeader bs = .ok h) :
    h.phoff.val+h.phnum.toNat*56≤bs.size ∧ h.shoff.val+h.shnum.toNat*64≤bs.size := by
  have peel {α ε : Type} (c : Prop) [Decidable c] (e : ε) (a : Except ε α) (x : α) :
      (if c then .error e else a) = .ok x ↔ ¬c ∧ a = .ok x := by by_cases c <;> simp_all
  unfold Parse.parseHeader at parsed
  by_cases small : bs.size < Layout.ehdrSize
  · rw [dif_pos small] at parsed; contradiction
  rw [dif_neg small] at parsed
  simp only [peel, Classical.not_not, Nat.not_lt, Except.ok.injEq] at parsed
  obtain ⟨_,_,_,hp,hs,bp,bss,_,rfl⟩ := parsed
  rw [hp] at bp
  rw [hs] at bss
  exact ⟨bp,bss⟩

#print axioms SlotFrame
#print axioms Apart
#print axioms SlotFrame.window
#print axioms SlotFrame.parseHeader
#print axioms SlotFrame.programs
#print axioms SlotFrame.sections
#print axioms table_bounds

end Patchelf.Research.ProductionRemoval
