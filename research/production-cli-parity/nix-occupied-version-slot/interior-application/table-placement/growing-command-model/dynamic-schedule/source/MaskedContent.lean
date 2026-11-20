import TableInputs
open Patchelf.Elf
namespace FixedOrigin.Relocations.Independent
set_option maxHeartbeats 800000
/-- The actual masked/shared-table growth used by preparePathTable preserves payloads. -/
theorem masked_content (page : Option Nat) (e : ElfFile) (mask : Array Bool)
    (shared : Bool) : ∀ j (hj : j < (growEOFWith page e (some mask) shared).sections.size)
      (he : j < e.sections.size),
    ((growEOFWith page e (some mask) shared).sections[j]'hj).content = (e.sections[j]'he).content := by
  cases page <;> cases hl : lastPtLoadIdx e.phdrs <;>
    simp only [growEOFWith,Bool.false_eq_true,↓reduceIte, hl]
  all_goals
    repeat first
      | exact fun j hj he => layoutForEncoding_sections_content e j hj he
      | exact fun j hj he => appendStaleSections_content _ _ _ _ j hj he
      | split

theorem masked_size (page : Option Nat) (e : ElfFile) (mask : Array Bool)
    (shared : Bool) : (growEOFWith page e (some mask) shared).sections.size = e.sections.size := by
  cases page <;> cases hl : lastPtLoadIdx e.phdrs <;>
    simp only [growEOFWith,Bool.false_eq_true,↓reduceIte, hl]
  all_goals
    repeat first
      | exact layoutForEncoding_sections_size e
      | exact PlaceFold.size_eq _ _
      | split

theorem custom_cases (e : ElfFile) (f : DynEntry → DynEntry) :
    syncDtAddrTagsInFile e f = e ∨
    ∃ (iDyn : Nat) (h : iDyn < e.sections.size) (dyn : Array DynEntry),
      (e.sections[iDyn]'h).content = .dynamic dyn ∧
      syncDtAddrTagsInFile e f =
        e.updateSectionContent iDyn (.dynamic (dyn.map f)) := by
  unfold syncDtAddrTagsInFile
  cases hI : e.dynamicIdx with
  | none =>
    cases e.dynamic <;> exact Or.inl rfl
  | some iDyn =>
    cases hD : e.dynamic with
    | none => exact Or.inl rfl
    | some dyn =>
      by_cases hLt : iDyn < e.sections.size
      · refine Or.inr ⟨iDyn, hLt, dyn, ?_, ?_⟩
        · unfold ElfFile.dynamic at hD
          rw [hI] at hD
          unfold ElfFile.contentAt at hD
          simp only [Option.bind_some] at hD
          rw [dif_pos hLt] at hD
          generalize hC : (e.sections[iDyn]'hLt).content = c at hD
          cases c with
          | dynamic dyn' => simp at hD; rw [hD]
          | raw _ => simp at hD
          | strtab _ => simp at hD
          | dynsym _ => simp at hD
          | versym _ => simp at hD
          | nobits _ => simp at hD
        · simp only [dif_pos hLt]
      · refine Or.inl ?_; simp only [dif_neg hLt]

theorem custom_layout (e : ElfFile) (f : DynEntry → DynEntry) :
    e.DynamicLayout (syncDtAddrTagsInFile e f) := by
  apply ElfFile.DynamicLayout.of_cases
  rcases custom_cases e f with same | ⟨i, hi, dyn, content, result⟩
  · exact Or.inl same
  · exact Or.inr ⟨i, hi, dyn, f, content, result⟩

end FixedOrigin.Relocations.Independent
#print axioms FixedOrigin.Relocations.Independent.masked_content
