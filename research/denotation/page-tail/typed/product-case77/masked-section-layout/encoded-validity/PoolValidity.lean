import Patchelf.Elf.LayoutEngine
open Patchelf Elf Layout
namespace TypedPlaced

/-- Replacing the elected dynamic string table preserves structural validity when its
    boundary bytes meet the ABI and the retained numerical references remain in range.
    The section-name table is a distinct reader. -/
theorem pool_valid (e : ElfFile) (i : Nat) (old new : StringTable)
    (ok : e.IsValid) (inside : i<e.sections.size) (row : e.sections[i].content=.strtab old)
    (index : e.dynstrIdx=some i) (separate : i≠e.header.shstrndx.toNat)
    (length : old.bytes.size≤new.bytes.size) (wf : new.AbiWellFormed) :
    (e.updateSectionContent i (.strtab new)).IsValid := by
  let c : SectionContent := .strtab new
  let t := e.updateSectionContent i c
  have n : t.sections.size=e.sections.size := by simp [t]
  have cell : ∀ h : i<t.sections.size, (t.sections[i]'h).content=c := fun h =>
    congrArg Elf.Section.content (e.updateSectionContent_getElem_self _ _ inside h)
  have kind j (hj : j<t.sections.size) : t.sections[j].type=(e.sections[j]'(n ▸ hj)).type := by
    by_cases eq : j=i
    · subst j; simp only [Section.type,cell,row,c,SectionContent.type]
    · exact e.updateSectionContent_type i c j (n ▸ hj) eq hj
  have name j (hj : j<t.sections.size) : t.sections[j].name=(e.sections[j]'(n ▸ hj)).name :=
    e.updateSectionContent_name i c j (n ▸ hj) hj
  have shard := e.updateSectionContent_shstrtab i c separate
  have indexed {α : Type} (sel : Option Nat) (f : Option SectionContent → α)
      (same : f (some c)=f (some (.strtab old))) : f (t.contentAt sel)=f (e.contentAt sel) := by
    cases sel with
    | none => rfl
    | some j =>
      by_cases eq : j=i
      · subst j
        simp only [ElfFile.contentAt,Option.bind_some,dif_pos inside,dif_pos (n.symm ▸ inside),row,cell,same]
      · rw [show t.contentAt (some j)=_ from e.updateSectionContent_contentAt_some_ne i c j eq]
  have select (ty : ShType) : t.findUniqueTypeIdx ty=e.findUniqueTypeIdx ty :=
    e.updateSectionContent_findUniqueTypeIdx i c ty (fun _ => by simp only [Section.type,row,c,SectionContent.type])
  have dyn : t.dynamic=e.dynamic := by
    unfold ElfFile.dynamic ElfFile.dynamicIdx
    rw [select]; exact indexed _ (fun | some (.dynamic x) => some x | _ => none) rfl
  have syms : t.dynsym=e.dynsym := by
    unfold ElfFile.dynsym ElfFile.dynsymIdx
    rw [select]; exact indexed _ (fun | some (.dynsym x) => some x | _ => none) rfl
  have was : e.dynstr=some old := by
    simp only [ElfFile.dynstr,index,ElfFile.contentAt,Option.bind_some,dif_pos inside,row]
  have now : t.dynstr=some new := by
    have ti : t.dynstrIdx=some i := (e.updateSectionContent_dynstrIdx _ _ separate).trans index
    simp only [ElfFile.dynstr,ti,ElfFile.contentAt,Option.bind_some,dif_pos (n.symm ▸ inside),cell,c]
  have all (f : Elf.Section → Bool) (oldOk : e.sections.all f) (single : f {e.sections[i] with content:=c}) :
      t.sections.all f := by
    rw [Array.all_eq_true] at oldOk ⊢
    intro j hj
    by_cases eq : j=i
    · subst j; rw [show t.sections[i]=_ from e.updateSectionContent_getElem_self _ _ inside hj]; exact single
    · rw [show t.sections[j]=_ from e.updateSectionContent_getElem_ne _ _ _ (n ▸ hj) eq hj]; exact oldOk j _
  have types (ty) (oldOk : e.typeUniqueAt ty) : t.typeUniqueAt ty :=
    fun a ha b hb x y => oldOk a _ b _ ((kind a ha).symm.trans x) ((kind b hb).symm.trans y)
  have names (st nm) (oldOk : e.nameUniqueAt st nm) : t.nameUniqueAt st nm :=
    fun a ha b hb x y => oldOk a _ b _ (by rwa [←name a ha]) (by rwa [←name b hb])
  change t.IsValid
  refine ⟨?_,fun h => (kind 0 h).trans (ok.sections_wf _),?_,?_,?_,?_,?_,?_⟩
  · simpa only [ElfFile.headerCountsConsistent,t,ElfFile.updateSectionContent_header,
      ElfFile.updateSectionContent_sections_size,ElfFile.updateSectionContent_phdrs] using ok.header_counts
  · exact all _ ok.strtabs_wf (by simpa only [ElfFile.Section.strtabWellFormedB,c,decide_eq_true_eq] using wf)
  · obtain ⟨term,ref⟩ := ok.dynamic_wf
    refine ⟨by simpa only [ElfFile.dynamicTerminated,dyn] using term,?_⟩
    intro rows st entries pool j hj tag
    obtain rfl := Option.some.inj (now.symm.trans pool)
    exact Nat.lt_of_lt_of_le (ref rows old (dyn ▸ entries) was j hj tag) length
  · intro rows st entries pool j hj
    obtain rfl := Option.some.inj (now.symm.trans pool)
    exact (ok.dynsym_wf rows old (syms ▸ entries) was j hj).imp_right (Nat.lt_of_lt_of_le · length)
  · exact all _ ok.content_wf (by simpa only [ElfFile.Section.contentWellFormedB,c,SectionContent.WellFormed,decide_eq_true_eq] using wf.1)
  · obtain ⟨a,b,d,f,g,h⟩ := ok.types_distinct
    exact ⟨types _ a,types _ b,types _ d,types _ f,types _ g,types _ h⟩
  · have u := ok.names_unique
    change t.namedSectionsUnique
    unfold ElfFile.namedSectionsUnique at u ⊢
    rw [show t.shstrtab=e.shstrtab from shard]
    cases h : e.shstrtab with
    | none => trivial
    | some st => simp only [h] at u;exact ⟨names _ _ u.1,names _ _ u.2⟩
end TypedPlaced
#print axioms TypedPlaced.pool_valid
