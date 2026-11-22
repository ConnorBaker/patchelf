import Patchelf.Elf.LayoutEngine
open Patchelf Elf Layout
namespace CutValidity

def Terminal (rs : Array DynEntry) : Prop :=
  ∃ n : 0<rs.size, rs[rs.size-1].tag=.null ∧ ∀ i (hi : i<rs.size), rs[i].tag=.null → i=rs.size-1

def Bound (rs : Array DynEntry) (ds : StringTable) : Prop :=
  ∀ i (hi : i<rs.size), rs[i].isStringRef=true → rs[i].value.toNat<ds.bytes.size

theorem dynamic_valid (e : ElfFile) (i : Nat) (old new : Array DynEntry)
    (ok : e.IsValid) (inside : i<e.sections.size) (row : e.sections[i].content=.dynamic old)
    (index : e.dynamicIdx=some i) 
    (term : Terminal new) (refs : ∀ ds, e.dynstr=some ds → Bound new ds) :
    (e.updateSectionContent i (.dynamic new)).IsValid := by
  let c : SectionContent := .dynamic new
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
  have shard : t.shstrtab=e.shstrtab := by
    by_cases sep : i≠e.header.shstrndx.toNat
    · exact e.updateSectionContent_shstrtab i c sep
    · have eq := Classical.not_not.mp sep
      unfold ElfFile.shstrtab
      rw [show t.header=e.header by simp [t],←eq]
      simp only [dif_pos inside,dif_pos (n.symm ▸ inside),cell,row,c]

  have indexed {α : Type} (sel : Option Nat) (f : Option SectionContent → α)
      (same : f (some c)=f (some (.dynamic old))) : f (t.contentAt sel)=f (e.contentAt sel) := by
    cases sel with
    | none => rfl
    | some j =>
      by_cases eq : j=i
      · subst j
        simp only [ElfFile.contentAt,Option.bind_some,dif_pos inside,dif_pos (n.symm ▸ inside),row,cell,same]
      · rw [show t.contentAt (some j)=_ from e.updateSectionContent_contentAt_some_ne i c j eq]
  have select (ty : ShType) : t.findUniqueTypeIdx ty=e.findUniqueTypeIdx ty :=
    e.updateSectionContent_findUniqueTypeIdx i c ty (fun _ => by simp only [Section.type,row,c,SectionContent.type])
  have syms : t.dynsym=e.dynsym := by
    unfold ElfFile.dynsym ElfFile.dynsymIdx
    rw [select]; exact indexed _ (fun | some (.dynsym x) => some x | _ => none) rfl
  have idx : t.dynstrIdx=e.dynstrIdx := by
    unfold ElfFile.dynstrIdx ElfFile.findIdxByName
    rw [shard]
    cases e.shstrtab with
    | none => rfl
    | some ds =>
      apply ElfFile.firstIdxWhereIn_congr _ _ _ n
      intro j hj _
      simp only [name j hj]
  have has : t.dynstr=e.dynstr := by
    unfold ElfFile.dynstr
    rw [idx]; exact indexed _ (fun | some (.strtab x) => some x | _ => none) rfl
  have now : t.dynamic=some new := by
    simp only [ElfFile.dynamic,ElfFile.dynamicIdx,select,show e.findUniqueTypeIdx _=some i from index,
      ElfFile.contentAt,Option.bind_some,dif_pos (n.symm ▸ inside),cell,c]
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
  · exact all _ ok.strtabs_wf rfl
  · constructor
    · intro xs h
      obtain rfl := Option.some.inj (now.symm.trans h)
      exact term
    · intro xs st h hp
      obtain rfl := Option.some.inj (now.symm.trans h)
      exact refs st (has.symm.trans hp)
  · intro xs st h hp
    exact ok.dynsym_wf xs st (syms ▸ h) (has.symm.trans hp)
  · apply all _ ok.content_wf
    obtain ⟨nz,last,_⟩ := term
    simpa only [ElfFile.Section.contentWellFormedB,c,SectionContent.WellFormed,
      Array.back?_eq_getElem?,Array.getElem?_eq_getElem (show new.size-1<new.size by omega),Option.any_some,
      decide_eq_true_eq] using last
  · obtain ⟨a,b,d,f,g,h⟩ := ok.types_distinct
    exact ⟨types _ a,types _ b,types _ d,types _ f,types _ g,types _ h⟩
  · have u := ok.names_unique
    change t.namedSectionsUnique
    unfold ElfFile.namedSectionsUnique at u ⊢
    rw [show t.shstrtab=e.shstrtab from shard]
    cases h : e.shstrtab with
    | none => trivial
    | some st => simp only [h] at u;exact ⟨names _ _ u.1,names _ _ u.2⟩
end CutValidity
#print axioms CutValidity.dynamic_valid
