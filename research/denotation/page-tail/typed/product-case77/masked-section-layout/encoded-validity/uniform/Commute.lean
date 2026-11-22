import PatchReads
open Patchelf Elf Adapter Layout
namespace TypedPlaced

private structure Change (i : Nat) (new : StringTable) (a b : ElfFile) : Prop where
  hi : i<a.sections.size
  separate : i≠a.header.shstrndx.toNat
  was : ∃ st, a.sections[i].content=.strtab st
  eq : b=a.updateSectionContent i (.strtab new)

private theorem Change.select (h : Change i new a b) (ty : ShType) :
    b.findUniqueTypeIdx ty=a.findUniqueTypeIdx ty := by
  rw [h.eq]
  obtain ⟨st,row⟩ := h.was
  exact a.updateSectionContent_findUniqueTypeIdx _ _ ty (by intro _; simp only [Section.type,row,SectionContent.type])

private theorem Change.different (h : Change i new a b) (t : ShType) (nt : t≠ShType.SHT_STRTAB)
    (sel : a.findUniqueTypeIdx t=some j) : j≠i := by
  obtain ⟨_,k⟩ := a.findUniqueTypeIdx_section_type _ _ sel
  obtain ⟨_,c⟩ := h.was
  rintro rfl
  exact nt (by simpa only [Section.type,c,SectionContent.type] using k.symm)

private theorem Change.write (h : Change i new a b) (j : Nat) (c : SectionContent)
    (ne : j≠i) (valid : j<a.sections.size) :
    Change i new (a.updateSectionContent j c) (b.updateSectionContent j c) := by
  have own := h.hi
  have bound : i<(a.updateSectionContent j c).sections.size := by simpa using own
  have dest : j<(a.updateSectionContent i (.strtab new)).sections.size := by simpa using valid
  obtain ⟨old,was⟩ := h.was
  refine ⟨bound,by simpa only [ElfFile.updateSectionContent_header] using h.separate,⟨old,?_⟩,?_⟩
  · rw [a.updateSectionContent_getElem_ne _ _ _ own ne.symm bound];exact was
  · rw [h.eq]
    simp only [ElfFile.updateSectionContent,dif_pos own,dif_pos valid,Array.size_set,
      Array.getElem_set_ne valid own ne,Array.getElem_set_ne own valid ne.symm]
    congr 1
    exact Array.set_comm _ _ ne.symm

private theorem Change.map (h : Change i new a b) (t : ShType) (nt : t≠ShType.SHT_STRTAB)
    (x : Option α) (y : Option β) (f : α → SectionContent) (g : β → SectionContent)
    (same : x.map f = y.map g) :
    Change i new (applyOpt a (a.findUniqueTypeIdx t) x f) (applyOpt b (b.findUniqueTypeIdx t) y g) := by
  rw [h.select]
  cases k : a.findUniqueTypeIdx t with
  | none => exact h
  | some j =>
    cases x <;> cases y <;> simp only [Option.map_none,Option.map_some,Option.some.injEq] at same
    · exact h
    · contradiction
    · contradiction
    · simp only [applyOpt,same]
      exact h.write j _ (h.different _ nt k) (a.findUniqueTypeIdx_section_type _ _ k).choose

private theorem Change.dynamic (h : Change i new a b) (v : ValidElfFile) (raw : ByteArray) :
    Change i new (applyDynamic a (freshPath v ByteArray.empty).dynamic)
      (applyDynamic b (freshPath v raw).dynamic) := by
  have idx : b.dynamicIdx=a.dynamicIdx := h.select .SHT_DYNAMIC
  unfold applyDynamic
  rw [idx]
  cases k : a.dynamicIdx with
  | none => exact h
  | some j =>
    have ne := h.different _ (by decide : ShType.SHT_DYNAMIC≠ShType.SHT_STRTAB) k
    obtain ⟨rows,old⟩ := dynamic_of_idx a k
    have same : b.dynamic=a.dynamic := by
      unfold ElfFile.dynamic
      rw [idx,k,h.eq,a.updateSectionContent_contentAt_some_ne _ _ _ ne]
    rw [same,old]
    cases d : v.dynamic with
    | none => simpa only [freshPath,setPathInPool,d,Option.map_none] using h
    | some entry =>
      simp only [freshPath,setPathInPool,d,Option.map_some]
      change Change _ _ (a.updateSectionContent j (.dynamic (patchDynamicEntries rows (originalDynamic v entry ByteArray.empty))))
        (b.updateSectionContent j (.dynamic (patchDynamicEntries rows (originalDynamic v entry raw))))
      rw [patchReads v entry raw rows]
      exact h.write j _ ne (a.findUniqueTypeIdx_section_type _ _ k).choose

private theorem Change.versions (h : Change i new a b) (ver : Option VerneedSection) :
    Change i new (applyVerneed a ver) (applyVerneed b ver) := by
  have same : b.verneedRaw=a.verneedRaw := by
    unfold ElfFile.verneedRaw ElfFile.verneedIdx
    rw [h.select]
    cases k : a.findUniqueTypeIdx .SHT_GNU_VERNEED with
    | none => rfl
    | some j => rw [h.eq,a.updateSectionContent_contentAt_some_ne _ _ _ (h.different _ (by decide) k)]
  unfold applyVerneed
  rw [same]
  exact h.map _ (by decide) _ _ _ _ rfl

private theorem Change.symbols (h : Change i new a b) (v : ValidElfFile) (raw : ByteArray) :
    Change i new (applyDynsym a (freshPath v ByteArray.empty).dynsym)
      (applyDynsym b (freshPath v raw).dynsym) := by
  apply h.map .SHT_DYNSYM (by decide)
  simp only [freshPath,setPathInPool,Option.map_map,Function.comp_def,SymbolSection.rebase,Array.map_map]
  rfl

private theorem Change.interpreter (h : Change i new a b) (ip : Option InterpSection)
    (remains : ∃ (hi : i<(applyInterp a ip).sections.size) (st : StringTable), ((applyInterp a ip).sections[i]'hi).content=.strtab st) :
    Change i new (applyInterp a ip) (applyInterp b ip) := by
  have names : b.interpIdx=a.interpIdx := h.eq ▸ a.updateSectionContent_findIdxByName _ _ _ h.separate
  unfold applyInterp at remains ⊢
  rw [names]
  cases k : a.interpIdx with
  | none => exact h
  | some j =>
    cases ip with
    | none => exact h
    | some path =>
      have hj : j<a.sections.size := by
        unfold ElfFile.interpIdx ElfFile.findIdxByName at k
        cases z : a.shstrtab with
        | none => simp only [z] at k;contradiction
        | some x => simp only [z] at k;exact (ElfFile.firstIdxWhereIn_some_implies _ _ _ k).choose
      apply h.write _ _ _ hj
      rintro rfl
      rw [k] at remains
      obtain ⟨bound,st,row⟩ := remains
      change ((a.updateSectionContent j (.raw _ _ path.toBytes)).sections[j]'bound).content=.strtab st at row
      rw [a.updateSectionContent_getElem_self _ _ hj bound] at row
      contradiction

theorem adapter_pool {i : Nat} (v : ValidElfFile) (e : ElfFile) (raw : ByteArray)
    (inside : i<e.sections.size) (pool : e.dynstrIdx=some i)
    (sep : i≠e.header.shstrndx.toNat)
    (retained : ∃ (hi : i<(anchor e v).sections.size) (st : StringTable), ((anchor e v).sections[i]'hi).content=.strtab st) :
    (Adapter.toElfFile e (freshPath v raw)).sections =
      ((anchor e v).updateSectionContent i (.strtab (v.dynstr.toTable.appendPathBytes raw).toTable)).sections := by
  let ds := (v.dynstr.toTable.appendPathBytes raw).toTable
  let base := (v.dynstr.toTable.appendPathBytes ByteArray.empty).toTable
  have start : Change i ds (applyDynstr e (freshPath v ByteArray.empty).dynstr) (applyDynstr e (freshPath v raw).dynstr) := by
    simp only [applyDynstr,pool]
    have hi : i<(e.updateSectionContent i (.strtab base)).sections.size := by simpa using inside
    change Change i ds (e.updateSectionContent i (.strtab base)) (e.updateSectionContent i (.strtab ds))
    refine ⟨hi,by simpa only [ElfFile.updateSectionContent_header] using sep,⟨base,congrArg Section.content (e.updateSectionContent_getElem_self _ _ inside hi)⟩,?_⟩
    simp [ElfFile.updateSectionContent,inside]
  have d := (start.symbols v raw).dynamic v raw
  have ver := d.map .SHT_GNU_VERSYM (by decide) v.versym v.versym SectionContent.versym SectionContent.versym rfl
  let hash := fun t : SysVHashSection => SectionContent.raw ShType.SHT_HASH (by decide) (SysVHashTable.write t.table)
  let ghash := fun t : GnuHashSection => SectionContent.raw ShType.SHT_GNU_HASH (by decide) (GnuHashTable.write t.table)
  have sysv := ver.map .SHT_HASH (by decide) v.sysvHash v.sysvHash hash hash rfl
  have gnu := sysv.map .SHT_GNU_HASH (by decide) v.gnuHash v.gnuHash ghash ghash rfl
  let left := applyGnuHash (applySysvHash (applyVersym (applyDynamic (applyDynsym
    (applyDynstr e (freshPath v ByteArray.empty).dynstr) (freshPath v ByteArray.empty).dynsym)
    (freshPath v ByteArray.empty).dynamic) v.versym) v.sysvHash) v.gnuHash
  let right := applyGnuHash (applySysvHash (applyVersym (applyDynamic (applyDynsym
    (applyDynstr e (freshPath v raw).dynstr) (freshPath v raw).dynsym)
    (freshPath v raw).dynamic) v.versym) v.sysvHash) v.gnuHash
  let finish := fun t : ElfFile => applyInterp (applyVerneed t v.verneed) v.interp
  have change := (gnu.versions v.verneed).interpreter v.interp retained
  have agree : finish right = (finish left).updateSectionContent i (.strtab ds) := change.eq
  have hi : i<(finish left).sections.size := change.hi
  change (finish right).sections = (ElfFile.updateSectionContent
    ⟨v.header,v.phdrs,(finish left).sections⟩ i (.strtab ds)).sections
  rw [agree]
  simp [ElfFile.updateSectionContent,hi]

end TypedPlaced
#print axioms TypedPlaced.adapter_pool

