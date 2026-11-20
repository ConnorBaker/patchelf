import Patchelf.Elf.Validate

namespace Patchelf.Elf

/-- Rebinding either pool to bytes of the same extent has no influence on the
ordinary validator's answer for a fixed decoded file. -/
theorem validate_pool_extent (e : ElfFile) (preserve : Bool) (d d' s s' : StringTable)
    (hd : d.bytes.size = d'.bytes.size) (hs : s.bytes.size = s'.bytes.size) :
    validateElfFile e preserve (some d) (some s) =
      validateElfFile e preserve (some d') (some s') := by
  have dr : e.dynamicStringRefsValid (some d) ↔ e.dynamicStringRefsValid (some d') := by
    simp [ElfFile.dynamicStringRefsValid, hd]
  have sr : e.dynsymNamesInBounds (some s) ↔ e.dynsymNamesInBounds (some s') := by
    simp [ElfFile.dynsymNamesInBounds, hs]
  have transfer {a b c f : Option StringTable} (v : e.IsValid a b)
      (x : e.dynamicStringRefsValid a → e.dynamicStringRefsValid c)
      (y : e.dynsymNamesInBounds b → e.dynsymNamesInBounds f) : e.IsValid c f :=
    { v with dynamic_wf := ⟨v.dynamic_wf.1, x v.dynamic_wf.2⟩, dynsym_wf := y v.dynsym_wf }
  have h : e.IsValid (some d) (some s) ↔ e.IsValid (some d') (some s') :=
    ⟨fun v => transfer v dr.mp sr.mp, fun v => transfer v dr.mpr sr.mpr⟩
  by_cases left : e.IsValid (some d) (some s)
  · simp only [validateElfFile, left, h.mp left, decide_true]
  · have right := mt h.mpr left
    simp only [validateElfFile, left, right, decide_false]

end Patchelf.Elf
