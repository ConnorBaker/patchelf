import Window
import NativeHeaderFrame
import DecodedFrame
open Patchelf Elf FileTrailer
namespace Restored
attribute [local irreducible] decodeSectionContent Decode.decodeShdr Decode.decodePhdr
abbrev rows (b : ByteArray) (h : ElfHeader) := Decode.decodeShdrs b h.shoff.val h.shnum.toNat
abbrev programs (b : ByteArray) (h : ElfHeader) := Decode.decodePhdrs b h.phoff.val h.phnum.toNat
def Rights (body : ByteArray) (h : ElfHeader) (r : Interval) : Prop :=
  Apart r 0 64 ∧ h.phoff.val + h.phnum.toNat*56 ≤ body.size ∧
    Apart r h.phoff.val (h.phnum.toNat*56) ∧ h.shoff.val+h.shnum.toNat*64≤body.size ∧
    Apart r h.shoff.val (h.shnum.toNat*64) ∧ ∀ sh ∈ rows body h, sh.type ≠ Layout.ShType.SHT_NULL →
      sh.type≠Layout.ShType.SHT_NOBITS → Apart r sh.offset.val sh.size.val
instance : Decidable (Rights body h r) := by unfold Rights; infer_instance

private theorem within (off : Apart r start (count*width)) (hi : i<count) :
    Apart r (start+i*width) width := by
  rcases off with zero|left|right
  · exact Or.inl ((Nat.mul_eq_zero.mp zero).resolve_left (by omega))
  · right; left
    have w := Nat.mul_le_mul_right width (show i+1≤count by omega)
    simp only [Nat.add_mul,Nat.one_mul] at w
    omega
  · exact Or.inr (Or.inr (by omega))

theorem readTables (g : CopyAt src body r) (h : ElfHeader) (ok : Rights body h r) :
    programs (patched src body r) h=programs body h ∧ rows (patched src body r) h=rows body h := by
  obtain ⟨_,pb,pf,sb,sf,_⟩ := ok
  have size := patched_size g
  constructor
  · apply Array.ext
    · simp [programs]
    · intro i hi _
      have k : i<h.phnum.toNat := by simpa [programs] using hi
      have n := Nat.mul_le_mul_right 56 (show i+1≤h.phnum.toNat by omega)
      simp only [Nat.add_mul,Nat.one_mul] at n
      unfold programs
      simp only [Decode.decodePhdrs_getElem]
      rw [decodePhdr_eq_slice _ _ (by omega),decodePhdr_eq_slice body _ (by omega),window g (within pf k)]
  · apply Array.ext
    · simp [rows]
    · intro i hi _
      have k : i<h.shnum.toNat := by simpa [rows] using hi
      have n := Nat.mul_le_mul_right 64 (show i+1≤h.shnum.toNat by omega)
      simp only [Nat.add_mul,Nat.one_mul] at n
      unfold rows
      simp only [Decode.decodeShdrs_getElem]
      rw [decodeShdr_eq_slice _ _ (by omega),decodeShdr_eq_slice body _ (by omega),window g (within sf k)]

theorem readRow (g : CopyAt src body r) (ok : Rights body h r) {sh : SectionHeader}
    (mem : sh ∈ rows body h) (live : sh.type≠Layout.ShType.SHT_NULL) :
    sectionFromShdr body sh = sectionFromShdr (patched src body r) sh := by
  unfold sectionFromShdr
  congr 1
  apply Research.ProductionInsertion.decodeSectionContent_frame _ _ _ _ rfl rfl
  intro backed
  exact (window g (ok.2.2.2.2.2 sh mem live backed)).symm
end Restored
