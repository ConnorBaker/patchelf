import TypedFrame
import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.Adapter Patchelf.CLI
namespace Patchelf.Research.FittingSlot
structure SourceSize (e : ElfFile) (i : Nat) (n : Nat) : Prop extends PoolOwner e i where
  inside : i < e.sections.size
  length : (e.sections[i]'inside).encodedSize = n

theorem SourceSize.shape (q : SourceSize e i p.bytes.size) (k : Nat)
    (hb : k < e.sections.size) (ht : k < (putPool e i p).sections.size) :
    let s := (putPool e i p).sections[k]'ht
    let old := e.sections[k]'hb
    s.type = old.type ∧ s.offset = old.offset ∧ s.encodedSize = old.encodedSize := by
  dsimp only
  by_cases eq : k = i
  · subst eq
    rw [ElfFile.updateSectionContent_getElem_self _ _ _ hb ht]
    exact ⟨(q.typed hb).symm,rfl,q.length.symm⟩
  · rw [ElfFile.updateSectionContent_getElem_ne _ _ _ _ hb eq ht]
    exact ⟨rfl,rfl,rfl⟩

theorem SourceSize.layout (q : SourceSize e i p.bytes.size) (valid : layoutAlreadyValid e = true) :
    layoutAlreadyValid (putPool e i p) = true := by
  obtain ⟨sep,head⟩ := (layoutAlreadyValid_iff e).mp valid
  apply (layoutAlreadyValid_iff _).mpr
  constructor
  · intro k hk j hj ne
    have bk : k < e.sections.size := by simpa [putPool] using hk
    have bj : j < e.sections.size := by simpa [putPool] using hj
    obtain ⟨ka,kb,kc⟩ := q.shape k bk hk
    obtain ⟨ja,jb,jc⟩ := q.shape j bj hj
    simpa only [ka,kb,kc,ja,jb,jc] using (show _ from sep k bk j bj ne)
  · intro k hk
    have bk : k < e.sections.size := by simpa [putPool] using hk
    obtain ⟨ka,kb,kc⟩ := q.shape k bk hk
    simpa only [ka,kb,kc,putPool,ElfFile.updateSectionContent_header,ElfFile.updateSectionContent_sections_size] using (show _ from head k bk)

theorem SourceSize.lost (q : SourceSize e i p.bytes.size) : lostMappings e (putPool e i p) = none := by
  unfold lostMappings
  dsimp only
  split <;> rename_i h
  · exfalso
    rw [Array.any_eq_true] at h
    obtain ⟨k,hk,bad⟩ := h
    have ht : k < (putPool e i p).sections.size := by simpa using hk
    have hb : k < e.sections.size := by simpa [putPool] using ht
    have sizes := (q.shape k hb ht).2.2
    simp only [Array.getElem_mapIdx,Array.getElem?_eq_getElem hb,Option.any_some, sizes, Nat.lt_irrefl,decide_false, Bool.and_false,Bool.false_and,id_eq,Bool.false_eq_true] at bad
  · rfl

theorem SourceSize.untouchedSizes (q : SourceSize e i p.bytes.size) (k : Nat)
    (orig : e.sections[k]? = some old) (edited : (putPool e i p).sections[k]? = some new) :
    new.encodedSize = old.encodedSize := by
  obtain ⟨hb,rfl⟩ := Array.getElem?_eq_some_iff.mp orig
  obtain ⟨ht,rfl⟩ := Array.getElem?_eq_some_iff.mp edited
  exact (q.shape _ hb ht).2.2


private theorem guard_none {α : Type} (b : Bool) (f : Unit → Option α) (bad : b = false) :
    ((guard b : Option Unit) >>= f) = none := by rw [bad]; rfl

theorem SourceSize.noPoolGrowth (q : SourceSize e i p.bytes.size) :
    PoolGrowth.extend? e (putPool e i p) = none := by
  unfold PoolGrowth.extend?
  rw [q.idx]
  change (e.sections[i]? >>= _) = none
  rw [Array.getElem?_eq_getElem q.inside]
  change ((putPool e i p).sections[i]? >>= _) = none
  have ht : i < (putPool e i p).sections.size := by simpa [putPool] using q.inside
  rw [Array.getElem?_eq_getElem ht]
  apply guard_none
  simp [(q.shape i q.inside ht).2.2]

theorem SourceSize.noDynamicGrowth (q : SourceSize e i p.bytes.size) (src : ByteArray)
    (idx : e.dynamicIdx = some k) (hb : k < e.sections.size) :
    coverDynamicGrowth? src e (putPool e i p) = none := by
  unfold coverDynamicGrowth?
  rw [idx]
  change (e.sections[k]? >>= _) = none
  rw [Array.getElem?_eq_getElem hb]
  change ((putPool e i p).sections[k]? >>= _) = none
  have ht : k < (putPool e i p).sections.size := by simpa [putPool] using hb
  rw [Array.getElem?_eq_getElem ht]
  apply guard_none
  simp [(q.shape k hb ht).2.2]

theorem SourceSize.sizeReaders (q : SourceSize e i p.bytes.size) (src out : ByteArray)
    (idx : e.dynamicIdx = some k) (hb : k < e.sections.size) :
    Patchelf.CLI.retainsDynamicSizeBytes src out e (putPool e i p) = true := by
  have ht : k < (putPool e i p).sections.size := by simpa [putPool] using hb
  unfold Patchelf.CLI.retainsDynamicSizeBytes
  simp only [idx,Array.getElem?_eq_getElem hb,Array.getElem?_eq_getElem ht,(q.shape k hb ht).2.2,
    Nat.le_refl,ite_true]
  rfl


theorem SourceSize.sync (q : SourceSize e i p.bytes.size) (orig : e.dynstr = some old)
    (sz : old.bytes.size = p.bytes.size) (coh : e.dynStrszCoherent) :
    syncDtStrszInFile (putPool e i p) = putPool e i p := by
  apply syncDtStrszInFile_eq_id
  intro ds st hd hs n hn tag
  have dynamic : (putPool e i p).dynamic = e.dynamic := by
    unfold ElfFile.dynamic ElfFile.dynamicIdx
    rw [q.toPoolOwner.content _ _ (by decide)]
  have ht : i < (putPool e i p).sections.size := by simpa [putPool] using q.inside
  have pool : (putPool e i p).dynstr = some p := by
    unfold ElfFile.dynstr
    rw [ElfFile.updateSectionContent_dynstrIdx _ _ _ q.header,q.idx]
    simp only [ElfFile.contentAt,Option.bind_some,dif_pos ht]
    rw [ElfFile.updateSectionContent_getElem_self _ _ _ q.inside ht]
  rw [pool] at hs
  cases hs
  exact (coh ds old (dynamic ▸ hd) orig n hn tag).trans sz

theorem SourceSize.encoded (q : SourceSize e i p.bytes.size) (src : ByteArray)
    (page : Option Nat) (idx : e.dynamicIdx = some k) (hb : k < e.sections.size)
    (orig : e.dynstr = some old) (sz : old.bytes.size = p.bytes.size)
    (coh : e.dynStrszCoherent) (valid : layoutAlreadyValid e = true) :
    encodeEditWith page e (putPool e i p) (some src) = encodeBody (putPool e i p) := by
  unfold encodeEditWith
  simp only [q.noPoolGrowth,Option.getD_none, Option.bind_some,q.noDynamicGrowth src idx hb,q.lost]
  unfold encodeWithTable
  rw [q.sync orig sz coh]
  simp [prepLayoutForEncodeWith,q.layout valid]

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


def originalValidation (e : ElfFile) : Option (PLift (OriginalValidation e)) := do
  let ⟨v⟩ ← fact e.IsValid
  let ⟨l⟩ ← fact (layoutAlreadyValid e = true)
  let ⟨i⟩ ← fact e.ptInterpAgreement
  let ⟨d⟩ ← fact e.ptDynamicAgreement
  let ⟨c⟩ ← fact e.segmentCongruence
  let ⟨s⟩ ← fact e.sectionFileInSomePtLoad
  return ⟨⟨v,l,i,d,c,s⟩⟩

theorem SourceSize.rewrite_valid {e : ElfFile} {old : StringSection} {text : ByteArray} {lo hi : Nat}
    (q : SourceSize e i old.bytes.size) (selected : e.dynstr = some old.toTable)
    (original : OriginalValidation e) (ordered : lo ≤ hi) (bound : hi < old.bytes.size)
    (fits : text.size ≤ hi-lo) (first : old.bytes[0]? = some 0) (positive : 0 < lo) :
    let t := putPool e i ⟨rewritePathRange old.bytes lo hi text⟩
    t.IsValid ∧ validateElfFile t = .ok () := by
  let p : StringTable := ⟨rewritePathRange old.bytes lo hi text⟩
  have size : p.bytes.size = old.bytes.size :=
    VerdefPath.rewrite_size old.bytes text lo hi ordered bound fits
  have abi : p.AbiWellFormed := ⟨pool_wf old lo hi text ordered bound fits, Or.inr
    ((VerdefPath.rewrite_outside old.bytes text lo hi 0 ordered bound fits (.inl positive)).trans first)⟩
  have frame : SourceSize e i p.bytes.size := size.symm ▸ q
  exact ⟨frame.valid (p := p) selected size.symm abi original.valid, frame.validator (p := p) selected size.symm abi original⟩
end Patchelf.Research.FittingSlot
