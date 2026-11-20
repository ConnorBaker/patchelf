import Patchelf.Elf.Validate

namespace Patchelf.Elf

/-- The structural validator and its diagnostic order are shared. The two
selected pool arguments affect exactly these two original index predicates. -/
theorem validate_pool_factors (e : ElfFile) (preserve : Bool) (d s : Option StringTable) :
    validateElfFile e preserve d s =
      if e.dynamicStringRefsValid d ∧ e.dynsymNamesInBounds s then
        validateElfFile e preserve none none else .error .isValidFailed := by
  have characterization : e.IsValid d s ↔ e.IsValid none none ∧
      e.dynamicStringRefsValid d ∧ e.dynsymNamesInBounds s := by
    constructor
    · intro v
      exact ⟨{v with dynamic_wf := ⟨v.dynamic_wf.1, by simp [ElfFile.dynamicStringRefsValid]⟩,
                     dynsym_wf := by simp [ElfFile.dynsymNamesInBounds]}, v.dynamic_wf.2, v.dynsym_wf⟩
    · rintro ⟨v, hr, hs⟩
      exact {v with dynamic_wf := ⟨v.dynamic_wf.1, hr⟩, dynsym_wf := hs}
  by_cases fields : e.dynamicStringRefsValid d ∧ e.dynsymNamesInBounds s
  · by_cases rest : e.IsValid none none
    · simp [validateElfFile, characterization.mpr ⟨rest, fields⟩, fields, rest]
    · have rejected : ¬ e.IsValid d s := fun h => rest (characterization.mp h).1
      simp [validateElfFile, rejected, fields, rest]
  · have rejected : ¬ e.IsValid d s := fun h => fields (characterization.mp h).2
    simp [validateElfFile, rejected, fields]

/-- Rebinding either pool to bytes of the same extent has no influence on the
ordinary validator's answer for a fixed decoded file. -/
theorem validate_pool_extent (e : ElfFile) (preserve : Bool) (d d' s s' : StringTable)
    (hd : d.bytes.size = d'.bytes.size) (hs : s.bytes.size = s'.bytes.size) :
    validateElfFile e preserve (some d) (some s) =
      validateElfFile e preserve (some d') (some s') := by
  rw [validate_pool_factors e preserve (some d) (some s), validate_pool_factors e preserve (some d') (some s')]
  simp [ElfFile.dynamicStringRefsValid, ElfFile.dynsymNamesInBounds, hd, hs]

end Patchelf.Elf
