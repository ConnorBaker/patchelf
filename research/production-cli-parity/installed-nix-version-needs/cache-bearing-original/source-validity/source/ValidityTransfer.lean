import CacheResume
open Patchelf.Elf Layout
namespace Patchelf.Elf.ResolutionCache.Phases

/-- Only intrinsic payload observations read by the actual typed validity
predicate. Symbol section ordinals and raw payloads may change. -/
structure ContentOrigin (old fresh : SectionContent) : Prop where
 kind : fresh.type = old.type
 strings : ∀ st, fresh = .strtab st → old = .strtab st
 dynamic : ∀ rows, fresh = .dynamic rows → old = .dynamic rows
 symbols : ∀ rows, fresh = .dynsym rows → ∃ prior, old = .dynsym prior ∧
  rows.map Symbol.st_name = prior.map Symbol.st_name

structure SectionOrigin (old fresh : Section) : Prop where
 name : fresh.name = old.name
 payload : ContentOrigin old.content fresh.content

theorem ContentOrigin.strtabs (r : ContentOrigin old fresh)
 (h : ElfFile.Section.strtabWellFormedB {name:=0,flags:=0,addr:=⟨0⟩,offset:=⟨0⟩,link:=0,info:=0,addralign:=⟨1⟩,entsize:=⟨0⟩,content:=old}=true) :
 ElfFile.Section.strtabWellFormedB {name:=0,flags:=0,addr:=⟨0⟩,offset:=⟨0⟩,link:=0,info:=0,addralign:=⟨1⟩,entsize:=⟨0⟩,content:=fresh}=true := by
 cases fresh with
 | strtab st => simpa [r.strings st rfl,ElfFile.Section.strtabWellFormedB] using h
 | raw => rfl
 | dynamic => rfl
 | dynsym => rfl
 | versym => rfl
 | nobits => rfl

theorem ContentOrigin.wf (r : ContentOrigin old fresh) (h : old.WellFormed) : fresh.WellFormed := by
 cases fresh with
 | strtab st => simpa [r.strings st rfl] using h
 | dynamic rows => simpa [r.dynamic rows rfl] using h
 | raw => trivial
 | dynsym => trivial
 | versym => trivial
 | nobits => trivial

structure SurvivingSections (old fresh : ElfFile) : Type where
 origin : Fin fresh.sections.size → Fin old.sections.size
 injective : Function.Injective origin
 zero : ∀ h : 0 < fresh.sections.size, (origin ⟨0,h⟩).val=0
 row : ∀ j, SectionOrigin old.sections[origin j] fresh.sections[j]
 names : fresh.shstrtab = old.shstrtab

 theorem SurvivingSections.types (r : SurvivingSections old fresh) (h : old.typeUniqueAt ty) :
 fresh.typeUniqueAt ty := by
 intro i hi j hj ai aj
 have si := (r.row ⟨i,hi⟩).payload.kind
 have sj := (r.row ⟨j,hj⟩).payload.kind
 have eq := h (r.origin ⟨i,hi⟩).val (r.origin ⟨i,hi⟩).isLt
  (r.origin ⟨j,hj⟩).val (r.origin ⟨j,hj⟩).isLt (si.symm.trans ai) (sj.symm.trans aj)
 exact congrArg Fin.val (r.injective (Fin.ext eq))

 theorem SurvivingSections.names_unique (r : SurvivingSections old fresh) (h : old.namedSectionsUnique) :
 fresh.namedSectionsUnique := by
 unfold ElfFile.namedSectionsUnique at h ⊢
 rw [r.names]
 cases hs : old.shstrtab with
 | none => trivial
 | some st =>
  rw [hs] at h
  have keep (nm) (p : old.nameUniqueAt st nm) : fresh.nameUniqueAt st nm := by
   intro i hi j hj ai aj
   have si := (r.row ⟨i,hi⟩).name
   have sj := (r.row ⟨j,hj⟩).name
   have eq := p (r.origin ⟨i,hi⟩).val (r.origin ⟨i,hi⟩).isLt
    (r.origin ⟨j,hj⟩).val (r.origin ⟨j,hj⟩).isLt ((congrArg (fun n : UInt32 => st.lookup n.toNat) si).symm.trans ai) ((congrArg (fun n : UInt32 => st.lookup n.toNat) sj).symm.trans aj)
   exact congrArg Fin.val (r.injective (Fin.ext eq))
  exact ⟨keep _ h.1,keep _ h.2⟩

theorem SurvivingSections.dynamic (r : SurvivingSections old fresh)
 (uniq : old.typeUniqueAt ShType.SHT_DYNAMIC) (h : fresh.dynamic = some rows) :
 old.dynamic = some rows := by
 obtain ⟨i,idx,hi,content⟩ := fresh.dynamic_eq_some_elim rows h
 let j := r.origin ⟨i,hi⟩
 have prior := (r.row ⟨i,hi⟩).payload.dynamic rows content
 have kind : old.sections[j].type = ShType.SHT_DYNAMIC := by
  change old.sections[j].content.type = _
  rw [prior]; rfl
 change old.sections[j.val].content = .dynamic rows at prior
 have selected := old.findUniqueTypeIdx_eq_some ShType.SHT_DYNAMIC j.val j.isLt kind uniq
 simp only [ElfFile.dynamic,ElfFile.dynamicIdx,selected,ElfFile.contentAt,Option.bind_some,
  dif_pos j.isLt,prior]

theorem unique_name_index (e : ElfFile) (st : StringTable) (nm : ByteArray) (i : Nat)
 (hi : i < e.sections.size) (table : e.shstrtab = some st)
 (read : st.lookup e.sections[i].name.toNat = some nm) (uniq : e.nameUniqueAt st nm) :
 e.findIdxByName nm = some i := by
 unfold ElfFile.findIdxByName
 rw [table]
 unfold ElfFile.firstIdxWhereIn
 rw [Array.findIdx?_eq_some_iff_getElem]
 refine ⟨hi,by simp [read],?_⟩
 intro j hj hit
 have small : j < e.sections.size := by omega
 have jr : st.lookup e.sections[j].name.toNat = some nm := by
  cases h : st.lookup e.sections[j].name.toNat with
  | none => simp [h] at hit
  | some b => simp only [h,decide_eq_true_eq] at hit; exact congrArg some hit
 have eq := uniq j small i hi jr read
 omega

theorem selected_name (e : ElfFile) (st : StringTable) (table : e.shstrtab = some st)
 (idx : e.findIdxByName nm = some i) :
 ∃ hi : i < e.sections.size, st.lookup e.sections[i].name.toNat = some nm := by
 unfold ElfFile.findIdxByName ElfFile.firstIdxWhereIn at idx
 rw [table] at idx
 obtain ⟨hi,hit,_⟩ := Array.findIdx?_eq_some_iff_getElem.mp idx
 refine ⟨hi,?_⟩
 cases h : st.lookup e.sections[i].name.toNat with
 | none => simp [h] at hit
 | some b => simp only [h,decide_eq_true_eq] at hit; exact congrArg some hit


theorem contentAt_elim (e : ElfFile) (idx : Option Nat) (c : SectionContent)
 (h : e.contentAt idx = some c) :
 ∃ i, idx=some i ∧ ∃ hi : i<e.sections.size, e.sections[i].content=c := by
 cases idx with
 | none => simp [ElfFile.contentAt] at h
 | some i =>
  by_cases hi : i<e.sections.size
  · exact ⟨i,rfl,hi,Option.some.inj (by simpa [ElfFile.contentAt,hi] using h)⟩
  · simp [ElfFile.contentAt,hi] at h

theorem dynsym_content (e : ElfFile) (h : e.dynsym = some rows) :
 e.contentAt e.dynsymIdx = some (.dynsym rows) := by
 unfold ElfFile.dynsym at h
 cases hc : e.contentAt e.dynsymIdx with
 | none => simp [hc] at h
 | some c => cases c <;> simp_all

theorem dynstr_content (e : ElfFile) (h : e.dynstr = some st) :
 e.contentAt e.dynstrIdx = some (.strtab st) := by
 unfold ElfFile.dynstr at h
 cases hc : e.contentAt e.dynstrIdx with
 | none => simp [hc] at h
 | some c => cases c <;> simp_all

theorem SurvivingSections.symbols (r : SurvivingSections old fresh)
 (uniq : old.typeUniqueAt ShType.SHT_DYNSYM) (h : fresh.dynsym = some rows) :
 ∃ prior, old.dynsym=some prior ∧ rows.map Symbol.st_name=prior.map Symbol.st_name := by
 obtain ⟨i,idx,hi,content⟩ := contentAt_elim fresh _ _ (dynsym_content fresh h)
 let j := r.origin ⟨i,hi⟩
 obtain ⟨prior,original,names⟩ := (r.row ⟨i,hi⟩).payload.symbols rows content
 change old.sections[j.val].content = .dynsym prior at original
 have kind : old.sections[j].type = ShType.SHT_DYNSYM := by
  change old.sections[j.val].content.type = _
  rw [original]; rfl
 have selected := old.findUniqueTypeIdx_eq_some ShType.SHT_DYNSYM j.val j.isLt kind uniq
 refine ⟨prior,?_,names⟩
 simp only [ElfFile.dynsym,ElfFile.dynsymIdx,selected,ElfFile.contentAt,Option.bind_some,
  dif_pos j.isLt,original]

theorem SurvivingSections.strings (r : SurvivingSections old fresh)
 (uniq : old.namedSectionsUnique) (h : fresh.dynstr = some pool) : old.dynstr=some pool := by
 obtain ⟨i,idx,hi,content⟩ := contentAt_elim fresh _ _ (dynstr_content fresh h)
 have select : fresh.findIdxByName ".dynstr".toUTF8=some i := idx
 cases table : fresh.shstrtab with
 | none => simp [ElfFile.findIdxByName,table] at select
 | some st =>
  have originalTable : old.shstrtab=some st := r.names.symm.trans table
  have unique : old.nameUniqueAt st ".dynstr".toUTF8 := by
   have u := uniq
   simp only [ElfFile.namedSectionsUnique,originalTable] at u
   exact u.1
  have read := (selected_name fresh st table select).2
  let j := r.origin ⟨i,hi⟩
  have prior := (r.row ⟨i,hi⟩).payload.strings pool content
  change old.sections[j.val].content = .strtab pool at prior
  have oldRead : st.lookup old.sections[j].name.toNat=some ".dynstr".toUTF8 :=
   (congrArg (fun n : UInt32 => st.lookup n.toNat) (r.row ⟨i,hi⟩).name).symm.trans read
  have selected := unique_name_index old st ".dynstr".toUTF8 j.val j.isLt originalTable oldRead unique
  simp only [ElfFile.dynstr,ElfFile.dynstrIdx,selected,ElfFile.contentAt,Option.bind_some,
   dif_pos j.isLt,prior]


theorem SectionOrigin.strtabs (r : SectionOrigin old fresh)
 (h : ElfFile.Section.strtabWellFormedB old=true) :
 ElfFile.Section.strtabWellFormedB fresh=true := by
 cases hf : fresh.content with
 | strtab st => simpa [ElfFile.Section.strtabWellFormedB,hf,r.payload.strings st hf] using h
 | raw => simp [ElfFile.Section.strtabWellFormedB,hf]
 | dynamic => simp [ElfFile.Section.strtabWellFormedB,hf]
 | dynsym => simp [ElfFile.Section.strtabWellFormedB,hf]
 | versym => simp [ElfFile.Section.strtabWellFormedB,hf]
 | nobits => simp [ElfFile.Section.strtabWellFormedB,hf]

/-- Actual ElfFile validity transfers through survivor origins; it places no
condition on changed raw bytes, symbol ordinals or program coordinates. -/
theorem SurvivingSections.valid (r : SurvivingSections old fresh)
 (h : old.IsValid) (counts : fresh.headerCountsConsistent) : fresh.IsValid := by
 refine ⟨counts,?_,?_,?_,?_,?_,?_,r.names_unique h.names_unique⟩
 · intro nonempty
   have j := r.origin ⟨0,nonempty⟩
   have prior := h.sections_wf (by have := j.isLt; omega)
   have same := (r.row ⟨0,nonempty⟩).payload.kind
   have zero := r.zero nonempty
   change fresh.sections[0].type=old.sections[(r.origin ⟨0,nonempty⟩).val].type at same
   simpa only [zero,prior] using same
 · apply Array.all_eq_true.mpr
   intro i hi
   exact (r.row ⟨i,hi⟩).strtabs
    (Array.all_eq_true.mp h.strtabs_wf _ (r.origin ⟨i,hi⟩).isLt)
 · constructor
   · intro dyn read
     exact h.dynamic_wf.1 dyn (r.dynamic h.types_distinct.1 read)
   · intro dyn ds dynRead dsRead i hi string
     exact h.dynamic_wf.2 dyn ds (r.dynamic h.types_distinct.1 dynRead)
      (r.strings h.names_unique dsRead) i hi string
 · intro syms ds symsRead dsRead i hi
   obtain ⟨prior,oldRead,names⟩ := r.symbols h.types_distinct.2.1 symsRead
   have sizes : syms.size=prior.size := by simpa using congrArg Array.size names
   have hj : i<prior.size := by omega
   have same : syms[i].st_name=prior[i].st_name := by
    have eq := congrArg (fun a : Array UInt32 => a[i]?) names
    simpa only [Array.getElem?_map,getElem?_pos syms i hi,getElem?_pos prior i hj,Option.map_some,Option.some.injEq] using eq
   rw [same]
   exact h.dynsym_wf prior ds oldRead (r.strings h.names_unique dsRead) i hj
 · apply Array.all_eq_true.mpr
   intro i hi
   have intrinsic := Array.all_eq_true.mp h.content_wf _ (r.origin ⟨i,hi⟩).isLt
   simp only [ElfFile.Section.contentWellFormedB,decide_eq_true_eq] at intrinsic ⊢
   exact (r.row ⟨i,hi⟩).payload.wf intrinsic
 · obtain ⟨a,b,c,d,e,f⟩ := h.types_distinct
   exact ⟨r.types a,r.types b,r.types c,r.types d,r.types e,r.types f⟩
end Patchelf.Elf.ResolutionCache.Phases
#print axioms Patchelf.Elf.ResolutionCache.Phases.SurvivingSections.valid
