import Patchelf.Elf.GrowEOF
open Patchelf.Elf Patchelf.Elf.Layout

private def withLoad (e : ElfFile) (offset : Nat) : ElfFile :=
  { e with phdrs := #[⟨.PT_LOAD, 4, ⟨offset⟩, ⟨0⟩, ⟨0⟩, ⟨1⟩, ⟨1⟩, ⟨4096⟩⟩] }

/-- The two images have identical section readings and header counts. Moving just
    the LOAD's file offset by one changes its congruence at 4096-byte alignment. -/
theorem sameSectionReads_doesNotDetermineCongruence (e : ElfFile) :
    (withLoad e 0).SameSectionReads (withLoad e 1) ∧
    ((withLoad e 0).headerCountsConsistent ↔ (withLoad e 1).headerCountsConsistent) ∧
    (withLoad e 0).segmentCongruence ∧ ¬ (withLoad e 1).segmentCongruence := by
  refine ⟨⟨rfl, rfl, fun _ _ _ => rfl⟩, Iff.rfl, ?_, ?_⟩
  · intro i hi _
    have h : i < 1 := hi
    have : i = 0 := by omega
    subst i
    exact Or.inr rfl
  · intro h
    exact (by decide : ¬ (4096 ≤ 1 ∨ 1 % 4096 = 0 % 4096)) (h 0 (by change 0 < 1; decide) rfl)
