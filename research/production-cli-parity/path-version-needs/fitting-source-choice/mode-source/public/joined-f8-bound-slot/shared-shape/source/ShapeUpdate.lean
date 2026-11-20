import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.Layout Patchelf.CLI
namespace Patchelf.Elf

structure ShapeUpdate (e : ElfFile) (i : Nat) (c : SectionContent) : Prop where
  kind : ∀ h : i < e.sections.size, c.type = (e.sections[i]'h).type
  length : ∀ h : i < e.sections.size,
    ({e.sections[i]'h with content := c} : Section).encodedSize = (e.sections[i]'h).encodedSize
  header : i ≠ e.header.shstrndx.toNat

theorem ShapeUpdate.shape (s : ShapeUpdate e i c) (k : Nat)
    (hb : k < e.sections.size) (ht : k < (e.updateSectionContent i c).sections.size) :
    let n := (e.updateSectionContent i c).sections[k]'ht
    let o := e.sections[k]'hb
    n.type = o.type ∧ n.offset = o.offset ∧ n.encodedSize = o.encodedSize ∧ n.flags = o.flags := by
  by_cases eq : k = i
  · subst k
    rw [ElfFile.updateSectionContent_getElem_self _ _ _ hb ht]
    exact ⟨s.kind hb,rfl,s.length hb,rfl⟩
  · rw [ElfFile.updateSectionContent_getElem_ne _ _ _ _ hb eq ht]
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem ShapeUpdate.layout (s : ShapeUpdate e i c)
    (valid : layoutAlreadyValid e = true) : layoutAlreadyValid (e.updateSectionContent i c) = true := by
  obtain ⟨sep,head⟩ := (layoutAlreadyValid_iff e).mp valid
  apply (layoutAlreadyValid_iff _).mpr
  constructor
  · intro k hk j hj ne
    have bk : k < e.sections.size := by simpa using hk
    have bj : j < e.sections.size := by simpa using hj
    obtain ⟨ka,kb,kc,_⟩ := s.shape k bk hk
    obtain ⟨ja,jb,jc,_⟩ := s.shape j bj hj
    simpa only [ka,kb,kc,ja,jb,jc] using (show _ from sep k bk j bj ne)
  · intro k hk
    have bk : k < e.sections.size := by simpa using hk
    obtain ⟨ka,kb,kc,_⟩ := s.shape k bk hk
    simpa only [ElfFile.updateSectionContent_header,ElfFile.updateSectionContent_sections_size,ka,kb,kc]
      using (show _ from head k bk)

theorem ShapeUpdate.programs (s : ShapeUpdate e i c)
    (it : e.ptInterpAgreement) (dt : e.ptDynamicAgreement) :
    (e.updateSectionContent i c).ptInterpAgreement ∧ (e.updateSectionContent i c).ptDynamicAgreement := by
  let agreement (v : ElfFile) (selected : Option Nat) (tag : PhType) : Prop :=
    match selected with
    | none => True
    | some k => ∀ hk : k < v.sections.size, ∀ j (hj : j < v.phdrs.size),
        (v.phdrs[j]'hj).type = tag → (v.phdrs[j]'hj).offset = (v.sections[k]'hk).offset
  have keep (selected tag) : agreement e selected tag → agreement (e.updateSectionContent i c) selected tag := by
    cases selected with
    | none => exact id
    | some k =>
      intro old hk j hj typ
      have hb : k < e.sections.size := by simpa using hk
      rw [(s.shape k hb hk).2.1]
      simpa only [ElfFile.updateSectionContent_phdrs] using old hb j (by simpa using hj) (by simpa using typ)
  change agreement _ _ .PT_INTERP ∧ agreement _ _ .PT_DYNAMIC
  unfold ElfFile.interpIdx ElfFile.dynamicIdx
  rw [ElfFile.updateSectionContent_findIdxByName _ _ _ _ s.header,
      ElfFile.updateSectionContent_findUniqueTypeIdx _ _ _ _ s.kind]
  exact ⟨keep _ _ it, keep _ _ dt⟩

theorem ShapeUpdate.cover (s : ShapeUpdate e i c)
    (orig : e.sectionFileInSomePtLoad) : (e.updateSectionContent i c).sectionFileInSomePtLoad := by
  intro k hk
  have hb : k < e.sections.size := by simpa using hk
  obtain ⟨ty,off,sz,flags⟩ := s.shape k hb hk
  simpa only [ElfFile.sectionInSomePtLoad,ElfFile.updateSectionContent_phdrs,ty,off,sz,flags]
    using orig k hb
end Patchelf.Elf
