import Patchelf.Elf.GrowEOF
open Patchelf.Elf Patchelf.Elf.Layout
namespace GrowIndependent
private def sec (ty : ShType) (off n : Nat) (h : ty.isStructural = false) : Section :=
  ⟨0,0,⟨off⟩,⟨off⟩,0,0,⟨1⟩,⟨0⟩,.raw ty h (ByteArray.mk (Array.replicate n 0))⟩
private def source (h : ElfHeader) : ElfFile :=
  ⟨{ h with phnum := 0, shnum := 3, phentsize := 56, shentsize := 64, shstrndx := 0 },
   #[], #[sec ShType.SHT_NULL 0 0 (by decide),sec ShType.SHT_PROGBITS 128 16 (by decide),sec ShType.SHT_PROGBITS 160 16 (by decide)]⟩
private def badCounts (h : ElfHeader) : ElfFile :=
  { source h with header := { (source h).header with phnum := 1 } }
private def overlap (h : ElfHeader) : ElfFile :=
  { source h with sections := #[sec ShType.SHT_NULL 0 0 (by decide),sec ShType.SHT_PROGBITS 128 16 (by decide),sec ShType.SHT_PROGBITS 128 16 (by decide)] }
private def header : ElfHeader :=
  ⟨⟨ByteArray.mk (Array.replicate 7 0), .systemV, ByteArray.mk (Array.replicate 8 0), rfl, rfl⟩,
   3,183,1,⟨0⟩,⟨64⟩,⟨256⟩,0,64,56,0,64,3,0⟩
theorem source_valid : (source header).IsValid := by decide +kernel
theorem same_reads_bad_counts : (source header).SameSectionReads (badCounts header) := by
  constructor <;> intros <;> rfl
theorem bad_counts_refuse : ¬ (badCounts header).headerCountsConsistent := by decide
theorem bad_counts_invalid : ¬ (badCounts header).IsValid := by
  intro hv
  exact (show ¬ (badCounts header).headerCountsConsistent by decide) hv.header_counts
theorem same_reads_overlapping : (source header).SameSectionReads (overlap header) := by
  refine ⟨rfl,rfl,?_⟩
  intro i hd hs
  cases i with
  | zero => rfl
  | succ i => cases i with
    | zero => rfl
    | succ i => cases i with
      | zero => rfl
      | succ i => simp [overlap] at hd; omega
theorem overlapping_valid : (overlap header).IsValid := by decide +kernel
theorem overlapping_nondisjoint : ¬ (overlap header).sectionsNonOverlapping := by decide
theorem overlapping_not_loadable : ¬ (overlap header).IsLoadable := by
  intro hv
  exact (show ¬ (overlap header).sectionsNonOverlapping by decide) hv.sections_nonoverlapping
-- Actual retained three-branch consumer obligations, without stronger source assumptions.
theorem main_body_consumer (page : Option Nat) (e : ElfFile) (i : Nat) (h : e.IsValid) :
    (growEOFWithMainBody page e i).IsValid := growEOFWithMainBody_preserves_valid page e i h
theorem fresh_load_consumer (page : Option Nat) (e : ElfFile) (h : e.IsValid) (fit : e.phdrs.size+1 < UInt16.size) :
    (growEOFWithFreshPtLoad page e).IsValid := growEOFWithFreshPtLoad_preserves_valid page e h fit
theorem relocated_load_consumer (page : Option Nat) (e : ElfFile) (h : e.IsValid) (fit : e.phdrs.size+1 < UInt16.size) :
    (growEOFWithFreshPtLoadReloc page e).IsValid := growEOFWithFreshPtLoadReloc_preserves_valid page e h fit
end GrowIndependent

#print axioms GrowIndependent.source_valid
#print axioms GrowIndependent.same_reads_bad_counts
#print axioms GrowIndependent.bad_counts_refuse
#print axioms GrowIndependent.bad_counts_invalid
#print axioms GrowIndependent.same_reads_overlapping
#print axioms GrowIndependent.overlapping_valid
#print axioms GrowIndependent.overlapping_nondisjoint
#print axioms GrowIndependent.overlapping_not_loadable
#print axioms GrowIndependent.main_body_consumer
#print axioms GrowIndependent.fresh_load_consumer
#print axioms GrowIndependent.relocated_load_consumer
