import FiniteValidation
import Patchelf.Elf.SectionOps
namespace Patchelf.Research.NeededValidation
open Elf Layout

inductive ContentChange (limit : Nat) : SectionContent → SectionContent → Prop where
  | same (c) : ContentChange limit c c
  | raw {ty h a b} (size : b.size = a.size) :
      ContentChange limit (.raw ty h a) (.raw ty h b)
  | dynamic {a b : Array DynEntry} (tags : b.map (·.tag) = a.map (·.tag))
      (bounds : ∀ x ∈ b, x.isStringRef = true → x.value.toNat < limit) :
      ContentChange limit (.dynamic a) (.dynamic b)

structure Transfer (e f : ElfFile) (limit : Nat) : Prop where
  header : f.header = e.header
  ph : f.phdrs = e.phdrs
  ns : f.sections.size = e.sections.size
  name : ∀ i (hf : i < f.sections.size) (he : i < e.sections.size), f.sections[i].name = e.sections[i].name
  flags : ∀ i (hf : i < f.sections.size) (he : i < e.sections.size), f.sections[i].flags = e.sections[i].flags
  offset : ∀ i (hf : i < f.sections.size) (he : i < e.sections.size), f.sections[i].offset = e.sections[i].offset
  payload : ∀ i (hf : i < f.sections.size) (he : i < e.sections.size),
    ContentChange limit e.sections[i].content f.sections[i].content
  limitFits : ∀ pool, e.dynstr = some pool → limit ≤ pool.bytes.size

private def asStr : SectionContent → Option StringTable | .strtab s => some s | _ => none
private def asSym : SectionContent → Option (Array Symbol) | .dynsym s => some s | _ => none
private theorem kinds (h : ContentChange k a b) : b.type = a.type := by cases h <;> rfl

private theorem tagSize {a b : Array DynEntry} (h : b.map (·.tag) = a.map (·.tag)) :
    b.size = a.size := by simpa using congrArg Array.size h
private theorem tagAt {a b : Array DynEntry} (h : b.map (·.tag) = a.map (·.tag)) (i)
    (hi : i < b.size) (hj : i < a.size) : b[i].tag = a[i].tag := by
  simpa [hi,hj] using congrArg (fun xs : Array DynTag => xs[i]?) h
private theorem tagBack {a b : Array DynEntry} (h : b.map (·.tag) = a.map (·.tag)) :
    b.back?.any (fun x => decide (x.tag = DynTag.null)) = a.back?.any (fun x => decide (x.tag = DynTag.null)) := by
  have t := congrArg (fun xs : Array DynTag => xs.back?.any (fun x => decide (x = DynTag.null))) h
  simpa [Array.back?_map,Option.any_map,Function.comp_def] using t

namespace Transfer
variable {e f : ElfFile} {lim : Nat} (w : Transfer e f lim)
include w
private theorem kind (hf : i < f.sections.size) (he : i < e.sections.size) :
    f.sections[i].type = e.sections[i].type := kinds (w.payload i hf he)
private theorem length (hf : i < f.sections.size) (he : i < e.sections.size) :
    f.sections[i].encodedSize = e.sections[i].encodedSize := by
  unfold Section.encodedSize
  generalize ha : e.sections[i].content = a
  generalize hb : f.sections[i].content = b
  have c := w.payload i hf he; rw [ha,hb] at c
  cases c with
  | same => rfl
  | raw size => exact size
  | dynamic tags _ => simp only [tagSize tags]

omit w in
private theorem strContent (h : ContentChange k a b) : asStr b = asStr a := by cases h <;> rfl
omit w in
private theorem symContent (h : ContentChange k a b) : asSym b = asSym a := by cases h <;> rfl
private theorem headerStr : f.shstrtab = e.shstrtab := by
  unfold ElfFile.shstrtab
  simp only [w.header]
  by_cases he : e.header.shstrndx.toNat < e.sections.size
  · have hf := he; rw [←w.ns] at hf
    rw [dif_pos hf,dif_pos he]
    exact strContent (w.payload _ hf he)
  · simp [he,w.ns]

private theorem byType (ty) : f.findUniqueTypeIdx ty = e.findUniqueTypeIdx ty := by
  apply ElfFile.firstIdxWhereIn_congr _ _ _ w.ns
  intro i h k; rw [w.kind h k]

private theorem byName (n) : f.findIdxByName n = e.findIdxByName n := by
  unfold ElfFile.findIdxByName
  rw [w.headerStr];split
  · rfl
  · apply ElfFile.firstIdxWhereIn_congr _ _ _ w.ns
    intro i h k; rw [w.name i h k]

private theorem project (p : SectionContent → Option α)
    (hp : ∀ {a b}, ContentChange lim a b → p b = p a) (j : Option Nat) :
    (f.contentAt j).bind p = (e.contentAt j).bind p := by
  cases j with
  | none => rfl
  | some i =>
    unfold ElfFile.contentAt; simp only [Option.bind_some]
    by_cases hi : i < e.sections.size
    · have hf := hi; rw [←w.ns] at hf
      simp [dif_pos hf,dif_pos hi,hp (w.payload _ hf hi)]
    · simp [hi,w.ns]
private theorem dynstr : f.dynstr = e.dynstr := by
  have expand (g : ElfFile) : g.dynstr = (g.contentAt g.dynstrIdx).bind asStr := by
    unfold ElfFile.dynstr
    cases g.contentAt g.dynstrIdx with
    | none => rfl
    | some c => cases c <;> rfl
  rw [expand,expand,show f.dynstrIdx = e.dynstrIdx from w.byName _]
  exact w.project asStr strContent e.dynstrIdx
private theorem dynsym : f.dynsym = e.dynsym := by
  have expand (g : ElfFile) : g.dynsym = (g.contentAt g.dynsymIdx).bind asSym := by
    unfold ElfFile.dynsym
    cases g.contentAt g.dynsymIdx with
    | none => rfl
    | some c => cases c <;> rfl
  rw [expand,expand,show f.dynsymIdx = e.dynsymIdx from w.byType _]
  exact w.project asSym symContent e.dynsymIdx
private theorem dynRows {b : Array DynEntry} (hf : f.dynamic = some b) :
    ∃ a, e.dynamic = some a ∧ (b = a ∨
      b.map (·.tag) = a.map (·.tag) ∧ ∀ x ∈ b, x.isStringRef = true → x.value.toNat < lim) := by
  obtain ⟨i,idx,fit,cb⟩ := f.dynamic_eq_some_elim b hf
  have ei : e.dynamicIdx = some i := (w.byType _).symm.trans idx
  have he : i < e.sections.size := w.ns ▸ fit
  have hh := w.payload i fit he
  rw [cb] at hh
  unfold ElfFile.dynamic ElfFile.contentAt; rw [ei]
  simp only [Option.bind_some,dif_pos he]
  generalize hc : e.sections[i].content = c at *
  cases hh with
  | same => exact ⟨_,rfl,Or.inl rfl⟩
  | dynamic tags bound => exact ⟨_,rfl,Or.inr ⟨tags,bound⟩⟩

private theorem dynWF (v : e.IsValid) : f.dynamicWellFormed := by
  constructor
  · intro b hb
    obtain ⟨a,ha,h⟩ := w.dynRows hb
    obtain ⟨nz,last,others⟩ := v.dynamic_wf.1 a ha
    rcases h with rfl | ⟨tags,_⟩
    · exact ⟨nz,last,others⟩
    · have n := tagSize tags
      refine ⟨by omega,?_,?_⟩
      · rw [tagAt tags _ _ (by omega)]
        simpa only [n] using last
      · intro i hi x
        have eq := tagAt tags i hi (by omega)
        simpa only [n] using others i (by omega) (eq.symm.trans x)
  · intro b p hb hp i hi string
    have oldp := w.dynstr.symm.trans hp
    obtain ⟨a,ha,h⟩ := w.dynRows hb
    rcases h with rfl | ⟨_,bound⟩
    · exact v.dynamic_wf.2 _ p ha oldp i hi string
    · exact Nat.lt_of_lt_of_le (bound _ (Array.getElem_mem hi) string) (w.limitFits p oldp)

omit w in
private theorem wfRow {s t : Section} (hh : ContentChange lim s.content t.content) :
    ElfFile.Section.strtabWellFormedB t = ElfFile.Section.strtabWellFormedB s ∧
    ElfFile.Section.contentWellFormedB t = ElfFile.Section.contentWellFormedB s := by
  unfold ElfFile.Section.strtabWellFormedB ElfFile.Section.contentWellFormedB
  generalize a : s.content = c at *
  generalize b : t.content = d at *
  cases hh with
  | same => exact ⟨rfl,rfl⟩
  | raw => exact ⟨rfl,rfl⟩
  | dynamic tags _ => exact ⟨rfl,by simp only [SectionContent.WellFormed,tagBack tags]; rfl⟩

theorem valid (src : e.IsValid) : f.IsValid := by
  constructor
  · simpa only [ElfFile.headerCountsConsistent,w.header,w.ns,w.ph] using src.header_counts
  · intro hf; exact (w.kind hf (w.ns ▸ hf)).trans (src.sections_wf (w.ns ▸ hf))
  · have h := src.strtabs_wf
    simp only [ElfFile.strtabsWellFormed,Array.all_eq_true] at h ⊢
    intro i hi
    rw [(wfRow (w.payload i hi (w.ns ▸ hi))).1];exact h i (w.ns ▸ hi)
  · exact w.dynWF src
  · intro ds st hd hp;exact src.dynsym_wf ds st (w.dynsym.symm.trans hd) (w.dynstr.symm.trans hp)
  · have h := src.content_wf
    simp only [ElfFile.sectionsContentWellFormed,Array.all_eq_true] at h ⊢
    intro i hi
    rw [(wfRow (w.payload i hi (w.ns ▸ hi))).2];exact h i (w.ns ▸ hi)
  · have keep (t) (h : e.typeUniqueAt t) : f.typeUniqueAt t := by
      intro i hi j hj ti tj
      exact h i (w.ns ▸ hi) j (w.ns ▸ hj) ((w.kind hi _).symm.trans ti) ((w.kind hj _).symm.trans tj)
    obtain ⟨a,b,c,d,g,z⟩ := src.types_distinct
    exact ⟨keep _ a,keep _ b,keep _ c,keep _ d,keep _ g,keep _ z⟩
  · have h := src.names_unique
    unfold ElfFile.namedSectionsUnique at h ⊢
    rw [w.headerStr]
    split at h
    · trivial
    · rename_i st eq
      have keep (n) (k : e.nameUniqueAt st n) : f.nameUniqueAt st n := by
        intro i hi j hj x y
        rw [w.name i hi (w.ns ▸ hi)] at x
        rw [w.name j hj (w.ns ▸ hj)] at y
        exact k i _ j _ x y
      exact ⟨keep _ h.1,keep _ h.2⟩
theorem accepted (before : validateElfFile e = .ok ()) : validateElfFile f = .ok () := by
  obtain ⟨src,sh,covered⟩ := ProductionInsertion.validate_iff e |>.mp before
  apply (ProductionInsertion.validate_iff f).mpr
  have geo (t : Nat) (hf : t<f.sections.size) :=
    And.intro (w.kind hf (w.ns ▸ hf)) (And.intro (w.offset t hf (w.ns ▸ hf)) (w.length hf (w.ns ▸ hf)))
  refine ⟨⟨w.valid src.toIsValid,?_,?_,?_,?_⟩,?_,?_⟩
  · intro i hi j hj ne
    obtain ⟨t,p,n⟩ := geo i hi
    obtain ⟨u,q,m⟩ := geo j hj
    simpa only [t,p,n,u,q,m] using src.sections_nonoverlapping i (w.ns ▸ hi) j (w.ns ▸ hj) ne
  · have old := src.pt_interp_agrees
    unfold ElfFile.ptInterpAgreement at old ⊢
    rw [show f.interpIdx = e.interpIdx from w.byName _]
    split at old
    · trivial
    · intro i j hj v
      rw [w.offset _ i (w.ns ▸ i)]
      simpa only [w.ph] using old (w.ns ▸ i) j (w.ph ▸ hj) (by simpa only [w.ph] using v)
  · have old := src.pt_dynamic_agrees
    unfold ElfFile.ptDynamicAgreement at old ⊢
    rw [show f.dynamicIdx = e.dynamicIdx from w.byType _]
    split at old
    · trivial
    · intro i j hj v
      rw [w.offset _ i (w.ns ▸ i)]
      simpa only [w.ph] using old (w.ns ▸ i) j (w.ph ▸ hj) (by simpa only [w.ph] using v)
  · simpa only [ElfFile.segmentCongruence,w.ph] using src.segment_congruent
  · intro i hi
    obtain ⟨t,p,n⟩ := geo i hi
    simpa only [t,p,n,w.header,w.ns] using sh i (w.ns ▸ hi)
  · intro i hi
    obtain ⟨t,p,n⟩ := geo i hi
    simpa only [ElfFile.sectionInSomePtLoad,t,p,n,w.flags i hi (w.ns ▸ hi),w.ph] using covered i (w.ns ▸ hi)
end Transfer
end Patchelf.Research.NeededValidation
