import AdapterPool
open Patchelf.Elf Patchelf.Elf.Adapter Patchelf.Elf.Layout
namespace FirstStage

structure DynamicOrigin (e : ElfFile) (i : Nat) (rows : Array DynEntry) : Prop where
  index : e.dynamicIdx = some i
  content : e.contentAt (some i) = some (.dynamic rows)

private theorem carry (h : DynamicOrigin e i rows) (j : Nat) (c : SectionContent) (ne : i ≠ j)
    (kind : ∀ h : j < e.sections.size, c.type = e.sections[j].type) :
    DynamicOrigin (e.updateSectionContent j c) i rows :=
  ⟨(ElfFile.updateSectionContent_dynamicIdx e j c kind).trans h.index,
    (ElfFile.updateSectionContent_contentAt_some_ne e j c i ne).trans h.content⟩

private theorem afterPool (h : DynamicOrigin e i rows) (ds : StringSection)
    (owner : ∀ j, e.dynstrIdx = some j → ∀ hj : j < e.sections.size, e.sections[j].type = ShType.SHT_STRTAB) :
    DynamicOrigin (applyDynstr e ds) i rows := by
  unfold applyDynstr
  cases idx : e.dynstrIdx with
  | none => exact h
  | some j =>
    apply carry h
    · intro eq
      subst j
      obtain ⟨hi,ty⟩ := ElfFile.type_at_dynamicIdx e i h.index
      have clash := ty.symm.trans (owner i idx hi)
      contradiction
    · exact fun hi => (owner j idx hi).symm

private theorem afterSymbols (h : DynamicOrigin e i rows) (symbols : Option (SymbolSection ds)) :
    DynamicOrigin (applyDynsym e symbols) i rows := by
  unfold applyDynsym applyOpt
  cases idx : e.dynsymIdx with
  | none => exact h
  | some j =>
    cases symbols with
    | none => exact h
    | some syms =>
      obtain ⟨_,ty⟩ := ElfFile.findUniqueTypeIdx_section_type e _ _ idx
      apply carry h
      · exact other e i _ h.content _ (by change ShType.SHT_DYNAMIC ≠ ShType.SHT_DYNSYM; decide) idx
      · exact fun _ => ty.symm

private theorem afterDynamic (h : DynamicOrigin e i rows) (d : DynamicSection ds) :
    (applyDynamic e (some d)).contentAt (some i) = some (.dynamic (patchDynamicEntries rows d)) := by
  have orig : e.dynamic = some rows := by simp [ElfFile.dynamic,h.index,h.content]
  obtain ⟨hi,_⟩ := ElfFile.type_at_dynamicIdx e i h.index
  unfold applyDynamic
  rw [h.index,orig]
  simp only [ElfFile.contentAt,Option.bind_some]
  rw [dif_pos (by simpa only [ElfFile.updateSectionContent_sections_size] using hi)]
  exact congrArg some (ElfFile.updateSectionContent_content_self _ _ _ _)

theorem toElf_rows (e : ElfFile) (v : ValidElfFile) (i : Nat) (rows : Array DynEntry)
    (d : DynamicSection v.dynstr) (changed : v.dynamic = some d) (origin : DynamicOrigin e i rows)
    (pool : ∀ j, e.dynstrIdx = some j → ∀ hj : j < e.sections.size, e.sections[j].type = ShType.SHT_STRTAB)
    (noInterp : v.interp = none) :
    (toElfFile e v).contentAt (some i) = some (.dynamic (patchDynamicEntries rows d)) := by
  unfold toElfFile
  change (applyInterp _ v.interp).contentAt _ = _
  rw [noInterp]
  have no (a : ElfFile) : applyInterp a none = a := by
    unfold applyInterp applyOpt; cases a.interpIdx <;> rfl
  rw [no,changed]
  apply typeOpt (different := by simp only [SectionContent.type]; decide)
  apply typeOpt (different := by simp only [SectionContent.type]; decide)
  apply typeOpt (different := by simp only [SectionContent.type]; decide)
  apply typeOpt (different := by simp only [SectionContent.type]; decide)
  exact afterDynamic (afterSymbols (afterPool origin _ pool) _) d
end FirstStage
#print axioms FirstStage.toElf_rows
