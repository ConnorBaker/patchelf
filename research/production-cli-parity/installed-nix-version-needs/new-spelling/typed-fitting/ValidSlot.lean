import PhysicalSlot
open Patchelf.Elf Patchelf.Elf.Adapter Patchelf.CLI
namespace Patchelf.Research.FittingSlot
theorem SourceSize.table (q : SourceSize e i p.bytes.size) : (putPool e i p).dynstr = some p := by
  have ht : i < (putPool e i p).sections.size := by simpa [putPool] using q.inside
  unfold ElfFile.dynstr
  rw [ElfFile.updateSectionContent_dynstrIdx _ _ _ q.header,q.idx]
  simp only [ElfFile.contentAt,Option.bind_some,dif_pos ht]
  rw [ElfFile.updateSectionContent_getElem_self _ _ _ q.inside ht]

theorem SourceSize.valid (q : SourceSize e i p.bytes.size) (orig : e.dynstr = some old)
    (sz : old.bytes.size = p.bytes.size) (abi : p.AbiWellFormed) (v : e.IsValid) :
    (putPool e i p).IsValid := by
  let t := putPool e i p
  have cnt : t.sections.size = e.sections.size := ElfFile.updateSectionContent_sections_size ..
  have dyn : t.dynamic = e.dynamic := by
    unfold ElfFile.dynamic ElfFile.dynamicIdx; rw [q.toPoolOwner.content _ _ (by decide)]
  have syms : t.dynsym = e.dynsym := by
    unfold ElfFile.dynsym ElfFile.dynsymIdx; rw [q.toPoolOwner.content _ _ (by decide)]
  have sub (pred : Section → Bool) (val : e.sections.all pred = true)
      (changed : pred {e.sections[i]'q.inside with content := .strtab p} = true) :
      t.sections.all pred = true := by
    rw [Array.all_eq_true] at val ⊢
    intro j hj
    have ho := cnt ▸ hj
    by_cases eq : j = i
    · subst eq; simpa only [t,putPool,ElfFile.updateSectionContent_getElem_self _ _ _ ho hj] using changed
    · simpa only [t,putPool,ElfFile.updateSectionContent_getElem_ne _ _ _ _ ho eq hj] using val j ho
  have kinds (ty) (good : e.typeUniqueAt ty) : t.typeUniqueAt ty := by
    intro j hj k hk r s
    exact good j (cnt ▸ hj) k (cnt ▸ hk) ((q.shape j _ hj).1.symm.trans r) ((q.shape k _ hk).1.symm.trans s)
  have names (st n) (good : e.nameUniqueAt st n) : t.nameUniqueAt st n := by
    intro j hj k hk r s
    exact good j (cnt ▸ hj) k (cnt ▸ hk)
      (by simpa only [t,putPool,ElfFile.updateSectionContent_name e i _ j (cnt ▸ hj) hj] using r)
      (by simpa only [t,putPool,ElfFile.updateSectionContent_name e i _ k (cnt ▸ hk) hk] using s)
  refine ⟨?_, fun h0 => (q.shape 0 _ h0).1.trans (v.sections_wf (cnt ▸ h0)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [putPool,ElfFile.headerCountsConsistent,ElfFile.updateSectionContent_header,
      ElfFile.updateSectionContent_phdrs,ElfFile.updateSectionContent_sections_size] using v.header_counts
  · exact sub _ v.strtabs_wf (decide_eq_true abi)
  · obtain ⟨term,refs⟩ := v.dynamic_wf
    refine ⟨fun ds he => term ds (dyn ▸ he),?_⟩
    intro ds st rd rp j hj atTag
    rw [q.table] at rp
    cases rp
    exact sz ▸ refs ds old (dyn ▸ rd) orig j hj atTag
  · intro ss st rd rp j hj
    rw [q.table] at rp
    cases rp
    exact sz ▸ v.dynsym_wf ss old (syms ▸ rd) orig j hj
  · exact sub _ v.content_wf (decide_eq_true abi.1)
  · obtain ⟨a,b,c,d,u,f⟩ := v.types_distinct
    exact ⟨kinds _ a,kinds _ b,kinds _ c,kinds _ d,kinds _ u,kinds _ f⟩
  · unfold ElfFile.namedSectionsUnique
    rw [ElfFile.updateSectionContent_shstrtab _ _ _ q.header]
    cases h : e.shstrtab with
    | none => trivial
    | some st =>
      have oldn := v.names_unique
      simp only [ElfFile.namedSectionsUnique,h] at oldn
      exact ⟨names _ _ oldn.1,names _ _ oldn.2⟩


theorem SourceSize.programs (q : SourceSize e i p.bytes.size) (it : e.ptInterpAgreement)
    (dt : e.ptDynamicAgreement) :
    (putPool e i p).ptInterpAgreement ∧ (putPool e i p).ptDynamicAgreement := by
  have off (k : Nat) (hk : k < (putPool e i p).sections.size) : ∃ hb : k < e.sections.size,
      ((putPool e i p).sections[k]'hk).offset = (e.sections[k]'hb).offset := by
    have hb : k < e.sections.size := by simpa [putPool] using hk
    exact ⟨hb,(q.shape k hb hk).2.1⟩
  constructor
  · unfold ElfFile.ptInterpAgreement ElfFile.interpIdx at it ⊢
    rw [ElfFile.updateSectionContent_findIdxByName _ _ _ _ q.header]
    cases eq : e.findIdxByName ".interp".toUTF8 with
    | none => trivial
    | some k =>
      rw [eq] at it
      intro hk j hj typ
      obtain ⟨hb,same⟩ := off k hk
      rw [same]
      simpa only [putPool,ElfFile.updateSectionContent_phdrs] using
        it hb j (by simpa [putPool] using hj) (by simpa [putPool] using typ)
  · unfold ElfFile.ptDynamicAgreement ElfFile.dynamicIdx at dt ⊢
    rw [q.toPoolOwner.types]
    cases eq : e.findUniqueTypeIdx Layout.ShType.SHT_DYNAMIC with
    | none => trivial
    | some k =>
      rw [eq] at dt
      intro hk j hj typ
      obtain ⟨hb,same⟩ := off k hk
      rw [same]
      simpa only [putPool,ElfFile.updateSectionContent_phdrs] using
        dt hb j (by simpa [putPool] using hj) (by simpa [putPool] using typ)

private theorem fold_fixed (n : Nat) (f : (k : Nat) → k < n → α → α) (x : α)
    (step : ∀ k hk, f k hk x = x) : n.fold f x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.fold_succ,ih]
    · exact step _ _
    · exact fun j hj => step j (by omega)

theorem covered (e : ElfFile) (cover : e.sectionFileInSomePtLoad) : firstOutOfLoadSection e = none := by
  unfold firstOutOfLoadSection
  apply fold_fixed
  intro k hk
  simp [cover k hk]

theorem SourceSize.cover (q : SourceSize e i p.bytes.size) (orig : e.sectionFileInSomePtLoad) :
    (putPool e i p).sectionFileInSomePtLoad := by
  intro k hk
  have hb : k < e.sections.size := by simpa [putPool] using hk
  have flags : ((putPool e i p).sections[k]'hk).flags = (e.sections[k]'hb).flags := by
    by_cases h : k=i
    · subst h; rw [ElfFile.updateSectionContent_getElem_self _ _ _ hb hk]
    · rw [ElfFile.updateSectionContent_getElem_ne _ _ _ _ hb h hk]
  obtain ⟨ty,off,sz⟩ := q.shape k hb hk
  simpa only [ElfFile.sectionInSomePtLoad,ty,off,sz,flags,putPool,ElfFile.updateSectionContent_phdrs]
    using orig k hb

structure OriginalValidation (e : ElfFile) : Prop where
  valid : e.IsValid
  layout : layoutAlreadyValid e = true
  interp : e.ptInterpAgreement
  dyn : e.ptDynamicAgreement
  congruence : e.segmentCongruence
  loads : e.sectionFileInSomePtLoad

theorem SourceSize.validator (q : SourceSize e i p.bytes.size) (orig : e.dynstr = some old)
    (sz : old.bytes.size = p.bytes.size) (abi : p.AbiWellFormed) (first : OriginalValidation e) :
    validateElfFile (putPool e i p) = .ok () := by
  obtain ⟨it,dt⟩ := q.programs first.interp first.dyn
  obtain ⟨sep,st⟩ := (layoutAlreadyValid_iff _).mp (q.layout first.layout)
  have congruence : (putPool e i p).segmentCongruence := by
    simpa only [ElfFile.segmentCongruence,putPool,ElfFile.updateSectionContent_phdrs] using first.congruence
  simp [validateElfFile,q.valid orig sz abi first.valid,sep,st,it,dt,congruence,covered _ (q.cover first.loads)]


theorem Accepted.valid_fit (a : Accepted src text e mode) (v : OriginalValidation e)
    (initial : a.typed.dynstr.bytes[0]? = some 0) (spare : 0 < a.start) :
    validateElfFile (putPool e a.pool ⟨rewritePathRange a.typed.dynstr.bytes a.start a.stop text⟩) = .ok () := by
  let p : StringTable := ⟨rewritePathRange a.typed.dynstr.bytes a.start a.stop text⟩
  have sz : p.bytes.size = a.typed.dynstr.size :=
    VerdefPath.rewrite_size _ _ _ _ a.before.ordered a.before.bound a.before.fits
  have abi : p.AbiWellFormed := by
    refine ⟨pool_wf _ _ _ _ a.before.ordered a.before.bound a.before.fits,Or.inr ?_⟩
    exact (VerdefPath.rewrite_outside _ _ _ _ 0 a.before.ordered a.before.bound a.before.fits (.inl spare)).trans initial
  have s : SourceSize e a.pool p.bytes.size := sz.symm ▸ a.before.pool
  exact s.validator a.before.templatePool sz.symm abi v

def originalValidation (e : ElfFile) : Option (PLift (OriginalValidation e)) := do
  let ⟨v⟩ ← fact e.IsValid
  let ⟨l⟩ ← fact (layoutAlreadyValid e = true)
  let ⟨i⟩ ← fact e.ptInterpAgreement
  let ⟨d⟩ ← fact e.ptDynamicAgreement
  let ⟨c⟩ ← fact e.segmentCongruence
  let ⟨s⟩ ← fact e.sectionFileInSomePtLoad
  return ⟨⟨v,l,i,d,c,s⟩⟩
end Patchelf.Research.FittingSlot
#print axioms Patchelf.Research.FittingSlot.Accepted.valid_fit
