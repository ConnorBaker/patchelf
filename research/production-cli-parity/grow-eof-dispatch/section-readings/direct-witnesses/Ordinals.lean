import Patchelf.Elf.GrowEOF
open Patchelf.Elf

def withoutPrograms (e : ElfFile) : ElfFile :=
  { e with header := { e.header with phnum := 0 }, phdrs := #[] }

/-- Source-erasing discriminator: the output predicate constrains only present rows. -/
theorem withoutPrograms_loadable {e : ElfFile} (good : e.IsLoadable) :
    (withoutPrograms e).IsLoadable := by
  have same : e.SameSectionReads (withoutPrograms e) := ⟨rfl, rfl, fun _ _ _ => rfl⟩
  have counts : (withoutPrograms e).headerCountsConsistent := ⟨rfl, good.header_counts.2⟩
  apply same.loadable (same.valid good.toIsValid counts) good.sections_nonoverlapping good.segment_congruent
  · intro i hd; exact (Nat.not_lt_zero i hd).elim
  · intro i hd; exact (Nat.not_lt_zero i hd).elim

/-- By contrast, every original ordinal remains in all four concrete layouts. -/
theorem fourPreserveOrdinals (e : ElfFile) (page : Option Nat) (last i : Nat) (h : i < e.phdrs.size) :
    i < (layoutForEncoding e).phdrs.size ∧ i < (growEOFWithMainBody page e last).phdrs.size ∧
    i < (growEOFWithFreshPtLoad page e).phdrs.size ∧ i < (growEOFWithFreshPtLoadReloc page e).phdrs.size := by
  simp only [layoutForEncoding_phdrs_size, growEOFWithMainBody_phdrs_size,
    growEOFWithFreshPtLoad_phdrs_size, growEOFWithFreshPtLoadReloc_phdrs_size]
  omega

/-- Boundary of the Linux program-header byte-count check for the ELF64 schema. -/
example : 0 < 56 * 1170 ∧ 56 * 1170 ≤ 65536 ∧ 65536 < 56 * 1171 ∧ 1171 < UInt16.size := by decide
