import ModeImage
import Patchelf.Elf.GrowEOF
open Patchelf.Elf Patchelf.Elf.Layout
namespace OriginalComparison.ModeValidity
set_option maxHeartbeats 500000

def retag (force : Bool) (d : DynEntry) : DynEntry :=
  if d.tag = .rpath ∨ d.tag = .runpath then
    {d with tag := if force then .rpath else .runpath}
  else d

theorem retag_null (force : Bool) (d : DynEntry) :
    (retag force d).tag = .null ↔ d.tag = .null := by
  simp only [retag]; split <;> rename_i h
  · rcases h with h | h <;> cases force <;> simp [h]
  · rfl

theorem retag_ref (force : Bool) (d : DynEntry) :
    (retag force d).isStringRef = d.isStringRef := by
  simp only [retag]; split <;> rename_i h
  · rcases h with h | h <;> cases force <;> simp [DynEntry.isStringRef,h]
  · rfl

theorem valid_retag (e : ElfFile)
    (hVal : e.IsValid) (ds : StringTable) (dyn : Array DynEntry) (iDyn : Nat)
    (hDs : e.dynstr = some ds) (hDyn : e.dynamic = some dyn)
    (hIdx : e.dynamicIdx = some iDyn) (hBound : iDyn < e.sections.size)
    (f : DynEntry → DynEntry) (hnull : ∀ d, (f d).tag = .null ↔ d.tag = .null)
    (href : ∀ d, (f d).isStringRef = d.isStringRef)
    (hvalue : ∀ d, d.isStringRef = true → (f d).value = d.value) :
    (e.updateSectionContent iDyn (.dynamic (dyn.map f))).IsValid := by
  have hContent : (e.sections[iDyn]'hBound).content = .dynamic dyn := by
    have hCa : e.contentAt e.dynamicIdx = some (.dynamic dyn) := by
      unfold ElfFile.dynamic at hDyn
      split at hDyn <;> first | (cases hDyn; assumption) | cases hDyn
    rw [hIdx] at hCa
    unfold ElfFile.contentAt at hCa
    simp only [Option.bind_some, dif_pos hBound] at hCa
    exact Option.some.inj hCa
  let e' := e.updateSectionContent iDyn
    (SectionContent.dynamic (dyn.map f))
  show e'.IsValid
  have hHeader : e'.header = e.header := by simp [e']
  have hPhdrs : e'.phdrs = e.phdrs := by simp [e']
  have hSecSize : e'.sections.size = e.sections.size := by simp [e']
  have hBound' : iDyn < e'.sections.size := by simp [hSecSize, hBound]
  have hOther : ∀ (j : Nat) (hj : j < e.sections.size) (_ : j ≠ iDyn)
      (hj' : j < e'.sections.size),
      e'.sections[j]'hj' = e.sections[j]'hj :=
    fun j hj hne hj' =>
      ElfFile.updateSectionContent_getElem_ne e _ _ _ hj hne hj'
  have hSelf : ∀ (h' : iDyn < e'.sections.size),
      e'.sections[iDyn]'h' = { e.sections[iDyn]'hBound with
        content := .dynamic (dyn.map f) } :=
    fun h' => ElfFile.updateSectionContent_getElem_self e _ _ hBound h'
  have hType_iDyn : (e.sections[iDyn]'hBound).type = ShType.SHT_DYNAMIC := by
    obtain ⟨_, hT⟩ := ElfFile.findUniqueTypeIdx_section_type e _ _ hIdx
    exact hT
  have hType : ∀ (j : Nat) (hj : j < e.sections.size)
      (hj' : j < e'.sections.size),
      (e'.sections[j]'hj').type = (e.sections[j]'hj).type := by
    intro j hj hj'
    by_cases hji : j = iDyn
    · subst hji
      rw [ElfFile.updateSectionContent_type_self _ _ _ hj hj']
      simp only [SectionContent.type, Section.type, hContent]
    · exact ElfFile.updateSectionContent_type _ _ _ _ hj hji hj'
  have hName : ∀ (j : Nat) (hj : j < e.sections.size)
      (hj' : j < e'.sections.size),
      (e'.sections[j]'hj').name = (e.sections[j]'hj).name :=
    fun j hj hj' => ElfFile.updateSectionContent_name _ _ _ _ hj hj'
  have hShstrNe : iDyn ≠ e.header.shstrndx.toNat :=
    ElfFile.shstrndx_ne_of_content_dynamic_of_dynstr e hBound hContent hDs
  have hDsEq' : e'.dynstr = e.dynstr := by
    apply ElfFile.updateSectionContent_dynstr_eq _ _ _ hShstrNe
    intro iStr hStr
    exact (ElfFile.dynstrIdx_target_ne_of_content_dynamic
      e hBound hContent hDs hStr).symm
  have hDsymEq' : e'.dynsym = e.dynsym := by
    apply ElfFile.updateSectionContent_dynsym_eq
    · simp [SectionContent.type]; decide
    · intro hi
      simp only [Section.type, hContent, SectionContent.type]; decide
    · intro iSym hSym hEq
      subst hEq
      obtain ⟨_, hT⟩ := ElfFile.findUniqueTypeIdx_section_type e _ _ hSym
      rw [hType_iDyn] at hT
      cases hT
  have hContentWFB : ∀ (j : Nat) (hj : j < e.sections.size)
      (hj' : j < e'.sections.size),
      ElfFile.Section.contentWellFormedB (e'.sections[j]'hj') =
        ElfFile.Section.contentWellFormedB (e.sections[j]'hj) := by
    intros j hj hj'
    by_cases hjEq : j = iDyn
    · subst hjEq; rw [hSelf hj']
      unfold ElfFile.Section.contentWellFormedB
      simp only [hContent]
      have back : (dyn.map f).back?.any (fun d => decide (d.tag = DynTag.null)) =
          dyn.back?.any (fun d => decide (d.tag = DynTag.null)) := by
        rw [Array.back?_map]
        cases dyn.back? <;> simp [hnull]
      simp only [SectionContent.WellFormed, back]
      rfl
    · rw [hOther j hj hjEq hj']
  have hStrtabWFB : ∀ (j : Nat) (hj : j < e.sections.size)
      (hj' : j < e'.sections.size),
      ElfFile.Section.strtabWellFormedB (e'.sections[j]'hj') =
        ElfFile.Section.strtabWellFormedB (e.sections[j]'hj) := by
    intros j hj hj'
    by_cases hjEq : j = iDyn
    · subst hjEq; rw [hSelf hj']
      unfold ElfFile.Section.strtabWellFormedB
      simp only [hContent]
    · rw [hOther j hj hjEq hj']
  refine
    { header_counts := ?_, sections_wf := ?_, strtabs_wf := ?_,
      dynamic_wf := ?_, dynsym_wf := ?_, content_wf := ?_,
      types_distinct := ?_, names_unique := ?_ }
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hVal.header_counts
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [hHeader, hPhdrs, hSecSize, h1, h2, h3, h4, h5]
  · intro h0
    have h0' : 0 < e.sections.size := by simpa [hSecSize] using h0
    rw [hType 0 h0' h0]
    exact hVal.sections_wf h0'
  · have hAll := hVal.strtabs_wf
    show e'.sections.all _ = true
    unfold ElfFile.strtabsWellFormed at hAll
    rw [Array.all_eq_true] at hAll ⊢
    intro j hj
    have hjE : j < e.sections.size := by simpa [hSecSize] using hj
    rw [hStrtabWFB j hjE hj]
    exact hAll j hjE
  · have hIdx' : e'.dynamicIdx = some iDyn := by
      rw [ElfFile.updateSectionContent_dynamicIdx e iDyn _
        (fun _ => by simp [Section.type, hContent, SectionContent.type])]; exact hIdx
    have hDyn' : e'.dynamic = some (dyn.map f) := by
      unfold ElfFile.dynamic
      rw [hIdx']
      simp only [ElfFile.contentAt, Option.bind_some, dif_pos hBound']
      rw [hSelf hBound']
    refine ⟨?_, ?_⟩
    · -- dynamicTerminated.
      intro d hd
      rw [hDyn'] at hd
      cases hd
      have ⟨hSize, hBack, hUnique⟩ := hVal.dynamic_wf.1 dyn hDyn
      have hSizeEq : (dyn.map f).size = dyn.size := Array.size_map ..
      refine ⟨hSizeEq ▸ hSize, ?_, ?_⟩
      · -- (dyn.map _)[size - 1].tag = .null
        simp only [Array.size_map]
        rw [Array.getElem_map]
        exact (hnull _).mpr hBack
      · -- uniqueness of DT_NULL position
        intros i hi hT
        rw [hSizeEq] at hi
        rw [Array.getElem_map] at hT
        have hT := (hnull _).mp hT
        rw [hSizeEq]
        exact hUnique i hi hT
    · -- dynamicStringRefsValid.
      intro d ds' hd hds'
      rw [hDyn'] at hd
      cases hd
      rw [hDsEq'] at hds'
      rw [hDs] at hds'
      cases hds'
      have hOrig := hVal.dynamic_wf.2 dyn ds hDyn hDs
      intros i hi hSR
      rw [show (dyn.map f).size = dyn.size from
            Array.size_map ..] at hi
      rw [Array.getElem_map]
      rw [Array.getElem_map] at hSR
      rw [href] at hSR
      rw [hvalue _ hSR]
      exact hOrig i hi hSR
  · intros syms ds' hSyms hDs'
    have hOrigSyms : e.dynsym = some syms := hDsymEq' ▸ hSyms
    have hOrigDs   : e.dynstr = some ds'  := hDsEq'   ▸ hDs'
    exact hVal.dynsym_wf syms ds' hOrigSyms hOrigDs
  · have hAll := hVal.content_wf
    show e'.sections.all _ = true
    unfold ElfFile.sectionsContentWellFormed at hAll
    rw [Array.all_eq_true] at hAll ⊢
    intro j hj
    have hjE : j < e.sections.size := by simpa [hSecSize] using hj
    rw [hContentWFB j hjE hj]
    exact hAll j hjE
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hVal.types_distinct
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> {
      intros i hi j hj hi_t hj_t
      have hiE : i < e.sections.size := by simpa [hSecSize] using hi
      have hjE : j < e.sections.size := by simpa [hSecSize] using hj
      rw [hType i hiE hi] at hi_t
      rw [hType j hjE hj] at hj_t
      first
      | exact h1 i hiE j hjE hi_t hj_t
      | exact h2 i hiE j hjE hi_t hj_t
      | exact h3 i hiE j hjE hi_t hj_t
      | exact h4 i hiE j hjE hi_t hj_t
      | exact h5 i hiE j hjE hi_t hj_t
      | exact h6 i hiE j hjE hi_t hj_t
    }
  · unfold ElfFile.namedSectionsUnique
    rw [ElfFile.updateSectionContent_shstrtab _ _ _ hShstrNe]
    cases hSt : e.shstrtab with
    | none => trivial
    | some st =>
        obtain ⟨h1, h2⟩ := by
          have := hVal.names_unique
          unfold ElfFile.namedSectionsUnique at this
          rw [hSt] at this; exact this
        constructor <;> {
          intros i hi j hj hi_n hj_n
          have hiE : i < e.sections.size := by simpa [hSecSize] using hi
          have hjE : j < e.sections.size := by simpa [hSecSize] using hj
          rw [hName i hiE hi] at hi_n
          rw [hName j hjE hj] at hj_n
          first
          | exact h1 i hiE j hjE hi_n hj_n
          | exact h2 i hiE j hjE hi_n hj_n
        }


end OriginalComparison.ModeValidity
