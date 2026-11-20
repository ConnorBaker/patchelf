import RetagValid
import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.Layout Patchelf.CLI
namespace OriginalComparison.ModeValidity
set_option maxHeartbeats 500000

abbrev replace (e : ElfFile) (i : Nat) (dyn : Array DynEntry) (f : DynEntry → DynEntry) :=
  e.updateSectionContent i (.dynamic (dyn.map f))

structure Selected (e : ElfFile) (i : Nat) (dyn : Array DynEntry) : Prop where
  bound : i < e.sections.size
  content : (e.sections[i]'bound).content = .dynamic dyn
  header : i ≠ e.header.shstrndx.toNat

theorem Selected.shape (s : Selected e i dyn) (f : DynEntry → DynEntry) (k : Nat)
    (hb : k < e.sections.size) (ht : k < (replace e i dyn f).sections.size) :
    let n := (replace e i dyn f).sections[k]'ht
    let o := e.sections[k]'hb
    n.type = o.type ∧ n.offset = o.offset ∧ n.encodedSize = o.encodedSize ∧ n.flags = o.flags := by
  by_cases eq : k = i
  · subst k
    rw [show (replace e i dyn f).sections[i]'ht =
      {e.sections[i]'hb with content := .dynamic (dyn.map f)} from
      ElfFile.updateSectionContent_getElem_self _ _ _ hb ht]
    simp [Section.type,Section.encodedSize,SectionContent.type,s.content]
  · rw [show (replace e i dyn f).sections[k]'ht = e.sections[k]'hb from
      ElfFile.updateSectionContent_getElem_ne _ _ _ _ hb eq ht]
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem Selected.layout (s : Selected e i dyn) (f : DynEntry → DynEntry)
    (valid : layoutAlreadyValid e = true) : layoutAlreadyValid (replace e i dyn f) = true := by
  obtain ⟨sep,head⟩ := (layoutAlreadyValid_iff e).mp valid
  apply (layoutAlreadyValid_iff _).mpr
  constructor
  · intro k hk j hj ne
    have bk : k < e.sections.size := by simpa [replace] using hk
    have bj : j < e.sections.size := by simpa [replace] using hj
    obtain ⟨ka,kb,kc,_⟩ := s.shape f k bk hk
    obtain ⟨ja,jb,jc,_⟩ := s.shape f j bj hj
    simpa only [ka,kb,kc,ja,jb,jc] using (show _ from sep k bk j bj ne)
  · intro k hk
    have bk : k < e.sections.size := by simpa [replace] using hk
    obtain ⟨ka,kb,kc,_⟩ := s.shape f k bk hk
    simpa only [replace,ElfFile.updateSectionContent_header,ElfFile.updateSectionContent_sections_size,ka,kb,kc]
      using (show _ from head k bk)

theorem Selected.programs (s : Selected e i dyn) (f : DynEntry → DynEntry)
    (it : e.ptInterpAgreement) (dt : e.ptDynamicAgreement) :
    (replace e i dyn f).ptInterpAgreement ∧ (replace e i dyn f).ptDynamicAgreement := by
  have types (ty) : (replace e i dyn f).findUniqueTypeIdx ty = e.findUniqueTypeIdx ty :=
    e.updateSectionContent_findUniqueTypeIdx _ _ _ (fun _ => by simp [Section.type,SectionContent.type,s.content])
  have off (k : Nat) (hk : k < (replace e i dyn f).sections.size) : ∃ hb : k < e.sections.size,
      ((replace e i dyn f).sections[k]'hk).offset = (e.sections[k]'hb).offset := by
    have hb : k < e.sections.size := by simpa [replace] using hk
    exact ⟨hb,(s.shape f k hb hk).2.1⟩
  constructor
  · unfold ElfFile.ptInterpAgreement ElfFile.interpIdx at it ⊢
    rw [ElfFile.updateSectionContent_findIdxByName _ _ _ _ s.header]
    cases eq : e.findIdxByName ".interp".toUTF8 with
    | none => trivial
    | some k =>
      rw [eq] at it
      intro hk j hj typ
      obtain ⟨hb,same⟩ := off k hk
      rw [same]
      simpa only [replace,ElfFile.updateSectionContent_phdrs] using
        it hb j (by simpa [replace] using hj) (by simpa [replace] using typ)
  · unfold ElfFile.ptDynamicAgreement ElfFile.dynamicIdx at dt ⊢
    rw [types]
    cases eq : e.findUniqueTypeIdx ShType.SHT_DYNAMIC with
    | none => trivial
    | some k =>
      rw [eq] at dt
      intro hk j hj typ
      obtain ⟨hb,same⟩ := off k hk
      rw [same]
      simpa only [replace,ElfFile.updateSectionContent_phdrs] using
        dt hb j (by simpa [replace] using hj) (by simpa [replace] using typ)

theorem Selected.cover (s : Selected e i dyn) (f : DynEntry → DynEntry)
    (orig : e.sectionFileInSomePtLoad) : (replace e i dyn f).sectionFileInSomePtLoad := by
  intro k hk
  have hb : k < e.sections.size := by simpa [replace] using hk
  obtain ⟨ty,off,sz,flags⟩ := s.shape f k hb hk
  simpa only [ElfFile.sectionInSomePtLoad,replace,ElfFile.updateSectionContent_phdrs,ty,off,sz,flags]
    using orig k hb
end OriginalComparison.ModeValidity
