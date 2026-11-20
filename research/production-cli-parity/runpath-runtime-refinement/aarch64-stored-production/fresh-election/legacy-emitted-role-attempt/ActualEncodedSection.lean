import ActualEncodedPHT
open Patchelf.Elf Patchelf.Elf.Layout Patchelf.Elf.Encoder Patchelf.Elf.Writer
namespace Patchelf.Elf.AllocationGeometry
/-- The selected role's actual emitted content, independent of the default synchronizer. -/
theorem section_byte (e : ElfFile) (separate : e.spliceRegionsDisjoint)
    (i : Nat) (hi : i < e.sections.size)
    (nonbits : (e.sections[i]'hi).type ≠ ShType.SHT_NOBITS)
    (nonnull : (e.sections[i]'hi).type ≠ ShType.SHT_NULL)
    (k : Nat) (bound : k < (e.sections[i]'hi).encodedSize) :
    Reader.readU8 (encodeBody e) ((e.sections[i]'hi).offset.val+k) =
      Reader.readU8 (e.sections[i]'hi).writeContent k := by
  rw [encodeBody_eq]
  apply readU8_foldl_section_recovers e.sections _ i hi nonbits nonnull
  · simpa only [splice_size,zeroBytes_size] using
      section_end_le_encodedFileSize e i hi nonbits nonnull
  · intro j hj ne
    rcases separate.sections_disjoint j hj i hi ne.symm with nb | nb | nl | nl | apart
    · exact Or.inl nb
    · exact (nonbits nb).elim
    · exact Or.inr (Or.inl nl)
    · exact (nonnull nl).elim
    · exact Or.inr (Or.inr apart)
  · intro j hj
    by_cases nb : (e.sections[j]'hj).type = ShType.SHT_NOBITS
    · exact Or.inl nb
    by_cases nl : (e.sections[j]'hj).type = ShType.SHT_NULL
    · exact Or.inr (Or.inl nl)
    exact Or.inr (Or.inr (by simpa only [splice_size,zeroBytes_size] using
      section_end_le_encodedFileSize e j hj nb nl))
  · exact bound
#print axioms section_byte
end Patchelf.Elf.AllocationGeometry
