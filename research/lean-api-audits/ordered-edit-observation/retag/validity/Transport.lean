import Core
import ShapeUpdate
open Patchelf.Elf Patchelf.Elf.Layout

namespace RetagValidity

/-- This action is by row position, so equal earlier path rows retain their tags. -/
abbrev rowsAfter (rows : Array DynEntry) (i : Nat) :=
  rows.mapIdx fun j r => if j = i then { r with tag := .rpath } else r

theorem source_valid (e : ElfFile) (valid : e.IsValid) (ds : StringTable) (dyn : Array DynEntry)
    (di i : Nat) (pool : e.dynstr = some ds) (rows : e.dynamic = some dyn)
    (idx : e.dynamicIdx = some di) (bound : di < e.sections.size)
    (inside : i < dyn.size) (chosen : dyn[i].tag = .runpath) :
    (e.updateSectionContent di (.dynamic (rowsAfter dyn i))).IsValid := by
  apply e.valid_dynamicRows valid ds dyn di pool rows idx bound _ (by simp [rowsAfter])
  · intro j hj
    by_cases eq : j = i <;> simp [rowsAfter,eq,chosen]
  · intro j hj
    by_cases eq : j = i
    · subst j; simp [rowsAfter,DynEntry.isStringRef,chosen]
    · simp [rowsAfter,eq]
  · intro j hj _
    by_cases eq : j = i <;> simp [rowsAfter,eq]

theorem source_checked (e : ElfFile) (valid : e.IsValid) (ds : StringTable) (dyn : Array DynEntry)
    (di i : Nat) (pool : e.dynstr = some ds) (rows : e.dynamic = some dyn)
    (idx : e.dynamicIdx = some di) (bound : di < e.sections.size)
    (inside : i < dyn.size) (chosen : dyn[i].tag = .runpath)
    (layout : layoutAlreadyValid e = true) (it : e.ptInterpAgreement) (dy : e.ptDynamicAgreement)
    (pg : e.segmentCongruence) (load : e.sectionFileInSomePtLoad) :
    let target := e.updateSectionContent di (.dynamic (rowsAfter dyn i))
    target.IsValid ∧ validateElfFile target = .ok () := by
  let target := e.updateSectionContent di (.dynamic (rowsAfter dyn i))
  have good := source_valid e valid ds dyn di i pool rows idx bound inside chosen
  have cell : (e.sections[di]'bound).content = .dynamic dyn := by
    unfold ElfFile.dynamic at rows
    rw [idx] at rows
    simp only [ElfFile.contentAt,Option.bind_some,dif_pos bound] at rows
    split at rows <;> simp_all
  have shape : ShapeUpdate e di (.dynamic (rowsAfter dyn i)) :=
    ⟨fun _ => by simp [Section.type,cell,SectionContent.type],
     fun _ => by simp [Section.encodedSize,cell,rowsAfter],
     ElfFile.shstrndx_ne_of_content_dynamic_of_dynstr e bound cell pool⟩
  obtain ⟨p,d⟩ := shape.programs it dy
  obtain ⟨s,t⟩ := (layoutAlreadyValid_iff _).mp (shape.layout layout)
  have con : target.segmentCongruence := by simpa only [target, ElfFile.segmentCongruence,ElfFile.updateSectionContent_phdrs] using pg
  have covered : firstOutOfLoadSection target = none := by
    rw [firstOutOfLoadSection,Nat.fold_eq_finRange_foldl]
    apply List.foldlRecOn (motive := (· = none)) _ _ rfl
    intro x hx j _
    simp [hx]; exact shape.cover load j.val j.isLt
  exact ⟨good, by simp [validateElfFile,good,s,t,p,d,con,covered,target]⟩

end RetagValidity
#print axioms RetagValidity.source_checked
