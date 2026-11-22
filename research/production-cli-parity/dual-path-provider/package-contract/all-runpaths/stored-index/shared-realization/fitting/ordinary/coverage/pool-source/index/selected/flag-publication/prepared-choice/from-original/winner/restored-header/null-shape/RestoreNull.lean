import WireValidation
open Patchelf Elf Layout Research.ProductionInsertion
namespace RestoreNull
private abbrev model (a : ByteArray) (h : ElfHeader) (ph : Array ProgramHeader) (rs : Array SectionHeader) :
    ElfFile := ⟨h,ph,sectionsFromShdrs a rs⟩
private abbrev Keep (a b : ByteArray) (rs : Array SectionHeader) :=
  ∀ r ∈ rs, r.type ≠ ShType.SHT_NULL → sectionFromShdr a r = sectionFromShdr b r

private theorem rawNull (b : ByteArray) (r : SectionHeader) (k : r.type=ShType.SHT_NULL) :
    ∃ bs, (sectionFromShdr b r).content = .raw ShType.SHT_NULL (by decide) bs := by
  have ty : (sectionFromShdr b r).content.type=ShType.SHT_NULL := (sectionFromShdr_type b r).trans k
  cases z : (sectionFromShdr b r).content <;> rw [z] at ty
  case raw t p bytes => exact ⟨bytes,by cases ty; rfl⟩
  all_goals simp only [SectionContent.type] at ty; exfalso; revert ty; decide

/-- A content projection may forget just the uninterpreted bytes of a NULL row. -/
private theorem seen (same : Keep a b rs) (r : SectionHeader) (mem : r ∈ rs)
    (f : SectionContent → α) (raw : ∀ x y, f (.raw ShType.SHT_NULL (by decide) x) =
      f (.raw ShType.SHT_NULL (by decide) y)) :
    f (sectionFromShdr a r).content = f (sectionFromShdr b r).content := by
  by_cases k : r.type=ShType.SHT_NULL
  · obtain ⟨x,hx⟩ := rawNull a r k
    obtain ⟨y,hy⟩ := rawNull b r k
    rw [hx,hy]; apply raw
  · rw [same r mem k]

private theorem atIndex (same : Keep a b rs) (i : Option Nat) (f : Option SectionContent → α)
    (raw : ∀ x y, f (some (.raw ShType.SHT_NULL (by decide) x)) =
      f (some (.raw ShType.SHT_NULL (by decide) y))) :
    f ((model a h ph rs).contentAt i) = f ((model b h ph rs).contentAt i) := by
  cases i with
  | none => rfl
  | some i =>
    simp only [ElfFile.contentAt,sectionsFromShdrs,Option.bind_some,Array.size_map,Array.getElem_map]
    split
    · exact seen same _ (Array.getElem_mem _) (fun c => f (some c)) raw
    · rfl

private theorem stringTable (same : Keep a b rs) :
    (model a h ph rs).shstrtab = (model b h ph rs).shstrtab := by
  simp only [ElfFile.shstrtab,sectionsFromShdrs,Array.size_map,Array.getElem_map]
  split
  · exact seen same _ (Array.getElem_mem _) (fun | .strtab s => some s | _ => none) (fun _ _ => rfl)
  · rfl

private theorem secName (bs : ByteArray) (r : SectionHeader) : (sectionFromShdr bs r).name = r.name := rfl
private theorem secOffset (bs : ByteArray) (r : SectionHeader) : (sectionFromShdr bs r).offset = r.offset := rfl
attribute [local irreducible] decodeSectionContent

private theorem indexName (same : Keep a b rs) (nm : ByteArray) :
    (model a h ph rs).findIdxByName nm = (model b h ph rs).findIdxByName nm := by
  unfold ElfFile.findIdxByName
  rw [stringTable (h:=h) (ph:=ph) same]
  split <;> simp [sectionsFromShdrs,ElfFile.firstIdxWhereIn,Array.findIdx?_map,Function.comp_def,secName]

private theorem indexKind (ty : ShType) :
    (model a h ph rs).findUniqueTypeIdx ty = (model b h ph rs).findUniqueTypeIdx ty := by
  simp [ElfFile.findUniqueTypeIdx,ElfFile.firstIdxWhereIn,sectionsFromShdrs,Array.findIdx?_map,Function.comp_def]

private theorem valid (same : Keep a b rs) (v : (model a h ph rs).IsValid) : (model b h ph rs).IsValid := by
  have dyn : (model a h ph rs).dynamic = (model b h ph rs).dynamic := by
    unfold ElfFile.dynamic ElfFile.dynamicIdx
    rw [indexKind (a:=a) (b:=b)]
    exact atIndex same _ (fun | some (.dynamic d) => some d | _ => none) (fun _ _ => rfl)
  have sym : (model a h ph rs).dynsym = (model b h ph rs).dynsym := by
    unfold ElfFile.dynsym ElfFile.dynsymIdx
    rw [indexKind (a:=a) (b:=b)]
    exact atIndex same _ (fun | some (.dynsym d) => some d | _ => none) (fun _ _ => rfl)
  have pool : (model a h ph rs).dynstr = (model b h ph rs).dynstr := by
    unfold ElfFile.dynstr ElfFile.dynstrIdx
    rw [indexName same]
    exact atIndex same _ (fun | some (.strtab d) => some d | _ => none) (fun _ _ => rfl)
  have all (f : SectionContent → Bool)
      (raw : ∀ x y, f (.raw ShType.SHT_NULL (by decide) x) = f (.raw ShType.SHT_NULL (by decide) y)) :
      ∀ i (hi : i < rs.size), f (sectionFromShdr a rs[i]).content = f (sectionFromShdr b rs[i]).content :=
    fun _ hi => seen same _ (Array.getElem_mem hi) f raw
  constructor
  · simpa [ElfFile.headerCountsConsistent,sectionsFromShdrs] using v.header_counts
  · simpa [ElfFile.sectionsWellFormed,sectionsFromShdrs] using v.sections_wf
  · have old := v.strtabs_wf
    rw [ElfFile.strtabsWellFormed,Array.all_eq_true] at old ⊢
    simp only [sectionsFromShdrs,Array.size_map,Array.getElem_map] at old ⊢
    intro i hi
    have eq := all (fun | .strtab s => decide s.AbiWellFormed | _ => true) (fun _ _ => rfl) i hi
    exact eq.symm.trans (old i hi)
  · simpa only [ElfFile.dynamicWellFormed,ElfFile.dynamicTerminated,ElfFile.dynamicStringRefsValid,←dyn,←pool] using v.dynamic_wf
  · simpa only [ElfFile.dynsymNamesInBounds,←sym,←pool] using v.dynsym_wf
  · have old := v.content_wf
    rw [ElfFile.sectionsContentWellFormed,Array.all_eq_true] at old ⊢
    simp only [sectionsFromShdrs,Array.size_map,Array.getElem_map] at old ⊢
    intro i hi
    exact (all (fun c => decide c.WellFormed) (fun _ _ => rfl) i hi).symm.trans (old i hi)
  · simpa [ElfFile.sectionsAtDistinctTypes,ElfFile.typeUniqueAt,sectionsFromShdrs] using v.types_distinct
  · have old := v.names_unique
    unfold ElfFile.namedSectionsUnique at old ⊢
    rw [stringTable (h:=h) (ph:=ph) same] at old
    cases st : (model b h ph rs).shstrtab
    · trivial
    · simpa only [st,ElfFile.nameUniqueAt,sectionsFromShdrs,Array.size_map,Array.getElem_map,secName] using old
private theorem geometry (same : Keep a b rs) (g : LoaderGeometry (model a h ph rs)) :
    LoaderGeometry (model b h ph rs) := by
    obtain ⟨ip,dy,co,lo⟩ := g
    refine ⟨?_,?_,co,?_⟩
    · unfold ElfFile.ptInterpAgreement ElfFile.interpIdx at ip ⊢
      rw [indexName (h:=h) (ph:=ph) same] at ip
      cases si : (model b h ph rs).findIdxByName ".interp".toUTF8
      · trivial
      · simpa only [si,sectionsFromShdrs,Array.size_map,Array.getElem_map,secOffset] using ip
    · unfold ElfFile.ptDynamicAgreement ElfFile.dynamicIdx at dy ⊢
      rw [indexKind (a:=a) (b:=b)] at dy
      cases si : (model b h ph rs).findUniqueTypeIdx ShType.SHT_DYNAMIC
      · trivial
      · simpa only [si,sectionsFromShdrs,Array.size_map,Array.getElem_map,secOffset] using dy
    · intro i hi
      have hj : i < rs.size := by simpa [sectionsFromShdrs] using hi
      have old := lo i (by simpa [sectionsFromShdrs] using hj)
      simp only [ElfFile.sectionInSomePtLoad,sectionsFromShdrs,Array.getElem_map,sectionFromShdr_type] at old ⊢
      by_cases k : rs[i].type = ShType.SHT_NULL
      · exact Or.inr (Or.inl k)
      · simpa only [same _ (Array.getElem_mem hj) k] using old
theorem structural (a b : ByteArray) (h : ElfHeader) (ph : Array ProgramHeader) (rs : Array SectionHeader)
    (same : ∀ r ∈ rs, r.type ≠ ShType.SHT_NULL → sectionFromShdr a r = sectionFromShdr b r) :
    let e : ElfFile := ⟨h,ph,sectionsFromShdrs a rs⟩
    let t : ElfFile := ⟨h,ph,sectionsFromShdrs b rs⟩
    e.IsValid ∧ LoaderGeometry e → t.IsValid ∧ LoaderGeometry t := by
  dsimp only
  intro ⟨v,g⟩
  exact ⟨valid same v,geometry same g⟩
end RestoreNull
#print axioms RestoreNull.structural
