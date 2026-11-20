import Patchelf.Elf.PoolGrowth
open Patchelf.Elf
namespace Patchelf.Elf.AllocationGeometry

theorem sync_layout (e : ElfFile) (rewrite : DynEntry → DynEntry) :
    e.DynamicLayout (syncDtAddrTagsInFile e rewrite) := by
  apply ElfFile.DynamicLayout.of_cases
  unfold syncDtAddrTagsInFile
  cases hI : e.dynamicIdx with
  | none => cases e.dynamic <;> exact Or.inl rfl
  | some i =>
    cases hD : e.dynamic with
    | none => exact Or.inl rfl
    | some rows =>
      by_cases hi : i < e.sections.size
      · refine Or.inr ⟨i,hi,rows,rewrite,?_,?_⟩
        · unfold ElfFile.dynamic at hD
          rw [hI] at hD
          unfold ElfFile.contentAt at hD
          simp only [Option.bind_some,dif_pos hi] at hD
          generalize hc : (e.sections[i]'hi).content = content at hD
          cases content <;> simp_all
        · simp only [dif_pos hi]
      · exact Or.inl (by simp only [dif_neg hi])

theorem prep_disjoint (page : Option Nat) (e : ElfFile) (sync : ElfFile → ElfFile)
    (syncShape : ∀ f : ElfFile, f.DynamicLayout (sync f))
    (null : ∀ h : 0 < e.sections.size, (e.sections[0]'h).type = Layout.ShType.SHT_NULL)
    (hp : e.headerPhdrDisjoint) (hs : e.headerShdrDisjoint)
    (ps : e.phdrShdrDisjoint) (hc : e.headerSectionDisjoint) (pc : e.phdrSectionDisjoint) :
    (prepLayoutForEncodeWith page e none sync).spliceRegionsDisjoint := by
  unfold prepLayoutForEncodeWith
  by_cases valid : layoutAlreadyValid e = true
  · simp only [valid, ↓reduceIte]
    obtain ⟨sections,table⟩ := (layoutAlreadyValid_iff e).mp valid
    exact ⟨sections,hp,hs,ps,hc,pc,table⟩
  · simp only [valid]
    exact RelocateSymbols.disjoint (ProgramTablePlacement.disjoint
      ((syncShape _).splice (growEOFWith_produces_spliceRegionsDisjoint page e null hp hs ps hc pc)))

/-- The actual encodeEditWith policy, when its source-computed LOAD mask is absent. -/
theorem edit_layout_disjoint (page : Option Nat) (before edited : ElfFile) :
    let placed := (PoolGrowth.extend? before edited).getD edited
    lostMappings before placed = none →
    (∀ h : 0 < placed.sections.size,
      (placed.sections[0]'h).type = Layout.ShType.SHT_NULL) →
    placed.headerPhdrDisjoint → placed.headerShdrDisjoint →
    placed.phdrShdrDisjoint → placed.headerSectionDisjoint → placed.phdrSectionDisjoint →
    (prepLayoutForEncodeWith page (syncDtStrszInFile placed) (lostMappings before placed)
      (fun target => syncDtAddrTagsInFile target (placedAddress before target))).spliceRegionsDisjoint := by
  intro placed noMask null hp hs ps hc pc
  rw [noMask]
  exact prep_disjoint page _ _ (fun target => sync_layout target _)
    (syncDtStrszInFile_section0Null placed null)
    (syncDtStrszInFile_headerPhdrDisjoint placed hp)
    (syncDtStrszInFile_headerShdrDisjoint placed hs)
    (syncDtStrszInFile_phdrShdrDisjoint placed ps)
    (syncDtStrszInFile_headerSectionDisjoint placed hc)
    (syncDtStrszInFile_phdrSectionDisjoint placed pc)

#print axioms edit_layout_disjoint
#print axioms sync_layout
#print axioms prep_disjoint
end Patchelf.Elf.AllocationGeometry
