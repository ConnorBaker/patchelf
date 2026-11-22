import Patchelf.Elf.LayoutEngine
open Patchelf Elf Layout
namespace StructuralReads
deriving instance DecidableEq for DynEntry, StringTable, Symbol, SectionContent

def content : SectionContent → SectionContent
  | .raw k ok _ => .raw k ok {}
  | x => x

def row (s : Elf.Section) := (s.name,content s.content)

theorem valid (a b : ElfFile) (v : a.IsValid) (counts : b.headerCountsConsistent)
    (shape : b.sections.map row=a.sections.map row) (nameTable : b.header.shstrndx=a.header.shstrndx) : b.IsValid := by
  have n : b.sections.size=a.sections.size := by simpa only [Array.size_map] using congrArg Array.size shape
  have atI (i : Nat) (h : i<b.sections.size) : row b.sections[i]=row (a.sections[i]'(n ▸ h)) := by
    have eq := congrArg (fun arr : Array _ => arr[i]?) shape
    simpa only [Array.getElem?_map,Array.getElem?_eq_getElem h,Array.getElem?_eq_getElem (n ▸ h),Option.map_some,Option.some.injEq] using eq
  have read {α : Type} (f : SectionContent → α) (keep : ∀ c, f (content c)=f c) (i : Nat) (h : i<b.sections.size) :
      f b.sections[i].content=f (a.sections[i]'(n ▸ h)).content :=
    (keep _).symm.trans ((congrArg f (congrArg Prod.snd (atI i h))).trans (keep _))
  have kind (i : Nat) (h : i<b.sections.size) : (b.sections[i]'h).type=(a.sections[i]'(n ▸ h)).type :=
    read SectionContent.type (by intro c; cases c <;> rfl) i h
  have project {α : Type} (idx : Option Nat) (f : Option SectionContent → α)
      (keeps : ∀ c, f (some (content c))=f (some c)) :
      f (b.contentAt idx)=f (a.contentAt idx) := by
    cases idx with
    | none => rfl
    | some i =>
      by_cases hi : i<b.sections.size
      · simpa only [ElfFile.contentAt,Option.bind_some,dif_pos hi,dif_pos (n ▸ hi)] using read (fun c => f (some c)) keeps i hi
      · simp [ElfFile.contentAt,hi,show ¬i<a.sections.size by omega]
  have ty (k : ShType) : b.findUniqueTypeIdx k=a.findUniqueTypeIdx k := by
    apply ElfFile.firstIdxWhereIn_congr _ _ _ n
    intro j h _
    simp only [kind j h]
  let asTable : SectionContent → Option StringTable := fun | .strtab x => some x | _ => none
  have st : ∀ c, asTable (content c)=asTable c := by intro c;cases c <;> rfl
  have names : b.shstrtab=a.shstrtab := by
    unfold ElfFile.shstrtab
    rw [nameTable]
    by_cases hi : a.header.shstrndx.toNat<b.sections.size
    · simpa only [dif_pos hi,dif_pos (n ▸ hi)] using read asTable st _ hi
    · simp [hi,show ¬a.header.shstrndx.toNat<a.sections.size by omega]
  have ix : b.dynstrIdx=a.dynstrIdx := by
    unfold ElfFile.dynstrIdx ElfFile.findIdxByName
    rw [names]
    cases a.shstrtab with
    | none => rfl
    | some ds =>
      apply ElfFile.firstIdxWhereIn_congr _ _ _ n
      intro j h _
      rw [show b.sections[j].name=(a.sections[j]'(n ▸ h)).name from congrArg Prod.fst (atI j h)]
  have str : b.dynstr=a.dynstr := by
    unfold ElfFile.dynstr
    rw [ix]
    exact project _ (fun | some (.strtab x) => some x | _ => none) (by intro c;cases c <;> rfl)
  have entries : b.dynamic=a.dynamic := by
    unfold ElfFile.dynamic ElfFile.dynamicIdx
    rw [ty]
    exact project _ (fun | some (.dynamic x) => some x | _ => none) (by intro c;cases c <;> rfl)
  have syms : b.dynsym=a.dynsym := by
    unfold ElfFile.dynsym ElfFile.dynsymIdx
    rw [ty]
    exact project _ (fun | some (.dynsym x) => some x | _ => none) (by intro c;cases c <;> rfl)
  have ts (ty) (uniq : a.typeUniqueAt ty) : b.typeUniqueAt ty :=
    fun i hi j hj x y => uniq _ _ _ _ ((kind _ hi).symm.trans x) ((kind _ hj).symm.trans y)
  have ns st nm (uniq : a.nameUniqueAt st nm) : b.nameUniqueAt st nm := by
    intro i hi j hj x y
    have left := congrArg Prod.fst (atI i hi)
    have right := congrArg Prod.fst (atI j hj)
    exact uniq _ _ _ _ (by rwa [←show (b.sections[i]'hi).name=(a.sections[i]'(n ▸ hi)).name from left])
      (by rwa [←show (b.sections[j]'hj).name=(a.sections[j]'(n ▸ hj)).name from right])
  refine ⟨counts,fun h => (kind _ h).trans (v.sections_wf _),?_,?_,?_,?_,?_,?_⟩
  · apply Array.all_eq_true.mpr
    intro i h
    let f : SectionContent → Bool := fun | .strtab t => decide t.AbiWellFormed | _ => true
    exact (read f (by intro c;cases c <;> rfl) i h).trans (Array.all_eq_true.mp v.strtabs_wf _ _)
  · simpa only [ElfFile.dynamicWellFormed,ElfFile.dynamicTerminated,ElfFile.dynamicStringRefsValid,entries,str] using v.dynamic_wf
  · simpa only [ElfFile.dynsymNamesInBounds,syms,str] using v.dynsym_wf
  · apply Array.all_eq_true.mpr
    intro i h
    exact (read (fun c => decide c.WellFormed) (by intro c;cases c <;> rfl) i h).trans (Array.all_eq_true.mp v.content_wf _ _)
  · obtain ⟨t,u,x,y,z,w⟩ := v.types_distinct
    exact ⟨ts _ t,ts _ u,ts _ x,ts _ y,ts _ z,ts _ w⟩
  · have u := v.names_unique
    unfold ElfFile.namedSectionsUnique at u ⊢
    rw [names]
    cases atName : a.shstrtab with
    | none => trivial
    | some st => simp only [atName] at u;exact ⟨ns _ _ u.1,ns _ _ u.2⟩
end StructuralReads
#print axioms StructuralReads.valid
