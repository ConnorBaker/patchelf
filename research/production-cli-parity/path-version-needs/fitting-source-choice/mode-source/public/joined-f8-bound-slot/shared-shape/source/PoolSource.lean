import RewriteRange
import ModeImage
import ShapeUpdate
namespace Patchelf.Research.FittingSlot
open Patchelf.Elf Patchelf.Research.VerdefPath
theorem pool_wf (s : StringSection) (lo hi : Nat) (p : ByteArray)
    (ord : lo ≤ hi) (bound : hi < s.bytes.size) (fit : p.size ≤ hi-lo) :
    (⟨rewritePathRange s.bytes lo hi p⟩ : StringTable).WellFormed := by
  have sz := rewrite_size s.bytes p lo hi ord bound fit
  have orig := s.wf
  rcases orig with empty | ⟨pos,last⟩
  · change s.bytes.size = 0 at empty
    omega
  · right
    refine ⟨by simpa only [sz] using pos, ?_⟩
    change s.bytes[s.bytes.size-1] = 0 at last
    have endbyte := rewrite_byte s.bytes p lo hi (s.bytes.size-1) ord bound fit
    have raw : s.bytes[s.bytes.size-1]? = some 0 := by
      rw [getElem?_pos s.bytes _ (by omega), last]
    have nxt : (rewritePathRange s.bytes lo hi p)[s.bytes.size-1]? = some 0 := by
      rw [endbyte]
      split <;> rename_i h
      · rfl
      · rw [if_neg (by omega),if_neg (by omega),raw]
    rw [getElem?_pos _ _ (by omega),Option.some.injEq] at nxt
    simpa only [sz] using nxt

end Patchelf.Research.FittingSlot

open Patchelf.Elf Patchelf.Elf.Adapter
namespace Patchelf.Research.FittingSlot
structure PoolOwner (e : ElfFile) (i : Nat) : Prop where
  typed : ∀ h : i < e.sections.size, (e.sections[i]'h).type = Layout.ShType.SHT_STRTAB
  idx : e.dynstrIdx = some i
  header : i ≠ e.header.shstrndx.toNat
  interp : ∀ j, e.interpIdx = some j → j ≠ i
abbrev putPool (e : ElfFile) (i : Nat) (p : StringTable) := e.updateSectionContent i (.strtab p)
theorem PoolOwner.types (q : PoolOwner e i) (p : StringTable) (ty : Layout.ShType) :
    (putPool e i p).findUniqueTypeIdx ty = e.findUniqueTypeIdx ty :=
  e.updateSectionContent_findUniqueTypeIdx _ _ _ (fun h => (q.typed h).symm)
theorem PoolOwner.away (q : PoolOwner e i) (ty : Layout.ShType) (diff : ty ≠ Layout.ShType.SHT_STRTAB)
    (hj : e.findUniqueTypeIdx ty = some j) : j ≠ i := by
  intro eq; subst eq
  obtain ⟨h,got⟩ := ElfFile.findUniqueTypeIdx_section_type e ty _ hj
  exact diff (got.symm.trans (q.typed h))
theorem PoolOwner.content (q : PoolOwner e i) (p : StringTable) (ty : Layout.ShType)
    (diff : ty ≠ Layout.ShType.SHT_STRTAB) :
    (putPool e i p).contentAt ((putPool e i p).findUniqueTypeIdx ty) = e.contentAt (e.findUniqueTypeIdx ty) := by
  rw [q.types]
  cases eq : e.findUniqueTypeIdx ty with
  | none => rfl
  | some j => exact ElfFile.updateSectionContent_contentAt_some_ne _ _ _ _ (q.away ty diff eq)


end Patchelf.Research.FittingSlot

open Patchelf.Elf Patchelf.Elf.Adapter Patchelf.CLI
namespace Patchelf.Research.FittingSlot
structure SourceSize (e : ElfFile) (i : Nat) (n : Nat) : Prop extends PoolOwner e i where
  inside : i < e.sections.size
  length : (e.sections[i]'inside).encodedSize = n

def SourceSize.update (q : SourceSize e i p.bytes.size) : ShapeUpdate e i (.strtab p) :=
  ⟨fun h => (q.typed h).symm, fun _ => q.length.symm, q.header⟩

theorem SourceSize.shape (q : SourceSize e i p.bytes.size) (k : Nat)
    (hb : k < e.sections.size) (ht : k < (putPool e i p).sections.size) :
    let s := (putPool e i p).sections[k]'ht
    let old := e.sections[k]'hb
    s.type = old.type ∧ s.offset = old.offset ∧ s.encodedSize = old.encodedSize := by
  obtain ⟨kind,off,len,_⟩ := q.update.shape k hb ht
  exact ⟨kind,off,len⟩

theorem SourceSize.layout (q : SourceSize e i p.bytes.size) (valid : layoutAlreadyValid e = true) :
    layoutAlreadyValid (putPool e i p) = true :=
  q.update.layout valid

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
  have dyn : (putPool e i p).dynamic = e.dynamic := by
    unfold ElfFile.dynamic ElfFile.dynamicIdx; rw [q.toPoolOwner.content _ _ (by decide)]
  have syms : (putPool e i p).dynsym = e.dynsym := by
    unfold ElfFile.dynsym ElfFile.dynsymIdx; rw [q.toPoolOwner.content _ _ (by decide)]
  have sub (pred : Section → Bool) (val : e.sections.all pred = true)
      (changed : pred {e.sections[i]'q.inside with content := .strtab p} = true) :
      t.sections.all pred = true := by
    rw [Array.all_eq_true_iff_forall_mem] at val ⊢
    intro x hx
    rw [ElfFile.updateSectionContent_sections _ _ _ q.inside] at hx
    exact (Array.mem_or_eq_of_mem_set hx).elim (val x) (fun eq => eq ▸ changed)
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
  · simpa [ElfFile.dynamicWellFormed,ElfFile.dynamicTerminated,ElfFile.dynamicStringRefsValid,
      dyn,q.table,orig,sz] using v.dynamic_wf
  · simpa [ElfFile.dynsymNamesInBounds,syms,q.table,orig,sz] using v.dynsym_wf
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
    (putPool e i p).ptInterpAgreement ∧ (putPool e i p).ptDynamicAgreement :=
  q.update.programs it dt

theorem covered (e : ElfFile) (cover : e.sectionFileInSomePtLoad) : firstOutOfLoadSection e = none := by
  rw [firstOutOfLoadSection,Nat.fold_eq_finRange_foldl]
  apply List.foldlRecOn (motive := (· = none)) _ _ rfl
  intro x hx i _
  simp [hx,cover i.val i.isLt]

theorem SourceSize.cover (q : SourceSize e i p.bytes.size) (orig : e.sectionFileInSomePtLoad) :
    (putPool e i p).sectionFileInSomePtLoad :=
  q.update.cover orig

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
