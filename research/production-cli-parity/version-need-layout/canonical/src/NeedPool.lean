import NeedApply
import Patchelf.Elf.SectionOps

namespace Patchelf.Research.NeedCanonical
open Elf

/-- Elect the version-need section, then follow its own numeric link to a string table. -/
def linkedPool (e : ElfFile) : Option StringTable := do
  let i ← e.verneedIdx
  let s ← e.sections[i]?
  let some (.strtab st) := e.contentAt (some s.link.toNat) | none
  return st

theorem linkedPool_after_apply (e : ElfFile) (idx : e.verneedIdx = some i) (rows : Array Verneed) :
    linkedPool (applyNeeds e rows) = linkedPool e := by
  let c := SectionContent.raw Layout.ShType.SHT_GNU_VERNEED (by decide) (payload rows)
  obtain ⟨hi,kind⟩ := e.findUniqueTypeIdx_section_type _ _ idx
  have updated : applyNeeds e rows = e.updateSectionContent i c := by
    simp [applyNeeds,Adapter.applyVerneed,Adapter.applyOpt,idx,c,payload]
  have active : (e.updateSectionContent i c).verneedIdx = some i :=
    (e.updateSectionContent_findUniqueTypeIdx i c _ (fun _ => kind.symm)).trans idx
  have hi' : i < (e.updateSectionContent i c).sections.size := by simpa using hi
  simp only [updated,linkedPool,active,idx,Bind.bind, Option.bind_some, Array.getElem?_eq_getElem hi',
    Array.getElem?_eq_getElem hi,e.updateSectionContent_getElem_self i c hi hi']
  by_cases self : e.sections[i].link.toNat = i
  · simp only [self,ElfFile.contentAt,Option.bind_some,dif_pos hi',dif_pos hi,
      e.updateSectionContent_getElem_self i c hi hi',c]
    unfold Section.type at kind
    cases h : e.sections[i].content <;> first | rfl | rw [h] at kind; exact False.elim ((by decide : Layout.ShType.SHT_STRTAB ≠ Layout.ShType.SHT_GNU_VERNEED) kind)
  · rw [e.updateSectionContent_contentAt_some_ne i c _ self]
end Patchelf.Research.NeedCanonical
