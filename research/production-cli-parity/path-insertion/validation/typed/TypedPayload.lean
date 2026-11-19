import Publication
namespace Patchelf.Research.ProductionInsertion
open Elf Elf.Layout

/-- Source bindings used by the typed parser for a pathless insertion.
The class-indexed section link and runtime pool must designate this same
string table on the selected profile. -/
structure Roles (e : ElfFile) (g : Growth e) (pool : StringTable) (old : Array DynEntry) : Prop where
  str : e.dynstrIdx = some g.pool.val
  dyn : e.dynamicIdx = some g.dynamic.val
  poolContent : e.sections[g.pool].content = .strtab pool
  dynContent : e.sections[g.dynamic].content = .dynamic old
  distinct : g.pool ≠ g.dynamic
  namesPool : e.header.shstrndx.toNat ≠ g.pool.val
  namesDynamic : e.header.shstrndx.toNat ≠ g.dynamic.val

/-- Statement about what actual ordinary decoding sees, before it decides
validity. All unchanged payloads are compared by section occurrence. -/
structure PayloadRows (e f : ElfFile) (g : Growth e) (pool : StringTable) (rows : Array DynEntry) where
  header : f.header = e.header
  ns : f.sections.size = e.sections.size
  np : f.phdrs.size = e.phdrs.size
  name : ∀ i : Fin e.sections.size, (f.sections[i.val]'(by have := i.isLt; omega)).name = e.sections[i].name
  content : ∀ i : Fin e.sections.size, (f.sections[i.val]'(by have := i.isLt; omega)).content =
    if i = g.pool then .strtab pool else if i = g.dynamic then .dynamic rows else e.sections[i].content

namespace PayloadRows
variable {e f : ElfFile} {g : Growth e} {p q : StringTable} {a b : Array DynEntry}
variable (r : Roles e g p a) (w : PayloadRows e f g q b)
include r w

private theorem kind (i : Nat) (h : i < f.sections.size) (hu : i < e.sections.size) :
    f.sections[i].type = e.sections[i].type := by
  let k : Fin e.sections.size := ⟨i,hu⟩
  change (f.sections[i].content).type = _
  rw [w.content k]
  split
  · rename_i hk
    change _ = e.sections[k].content.type
    rw [(congrArg (fun j : Fin e.sections.size => e.sections[j].content) hk).trans r.poolContent]; rfl
  · split
    · rename_i hk
      change _ = e.sections[k].content.type
      rw [(congrArg (fun j : Fin e.sections.size => e.sections[j].content) hk).trans r.dynContent]; rfl
    · rfl

private theorem types (ty : ShType) : f.findUniqueTypeIdx ty = e.findUniqueTypeIdx ty := by
  apply ElfFile.firstIdxWhereIn_congr _ _ _ w.ns
  intro i h k
  rw [kind r w i h k]

private theorem sameNames : f.shstrtab = e.shstrtab := by
  unfold ElfFile.shstrtab
  simp only [w.header]
  split <;> rename_i test
  · have h := lt_of_lt_of_eq test w.ns
    rw [dif_pos h]
    let i : Fin e.sections.size := ⟨_,h⟩
    rw [w.content i,if_neg (fun eq => r.namesPool (congrArg Fin.val eq)),
      if_neg (fun eq => r.namesDynamic (congrArg Fin.val eq))]
    rfl
  · rw [dif_neg (by simpa only [w.ns] using test)]

theorem names (name : ByteArray) : f.findIdxByName name = e.findIdxByName name := by
  unfold ElfFile.findIdxByName
  rw [sameNames r w]; split
  · rfl
  · apply ElfFile.firstIdxWhereIn_congr _ _ _ w.ns
    intro i h k
    rw [w.name ⟨i,k⟩]; rfl

omit r in
private theorem selected (i : Fin e.sections.size) :
    f.contentAt (some i.val) = some (if i=g.pool then .strtab q else if i=g.dynamic then .dynamic b else e.sections[i].content) := by
  have h : i.val < f.sections.size := by rw [w.ns]; exact i.isLt
  simp [ElfFile.contentAt,h,w.content i]

omit r w in
private theorem oldSelected (i : Fin e.sections.size) : e.contentAt (some i.val) = some e.sections[i].content := by
  simp [ElfFile.contentAt,i.isLt]

theorem tables : e.dynstr = some p ∧ f.dynstr = some q ∧ f.dynamic = some b := by
  refine ⟨?_,?_,?_⟩
  · unfold ElfFile.dynstr
    rw [r.str,oldSelected g.pool,r.poolContent]
  · have h : f.dynstrIdx = some g.pool.val := (names r w _).trans r.str
    simp [ElfFile.dynstr,h,selected w]
  · have h : f.dynamicIdx = some g.dynamic.val := (types r w _).trans r.dyn
    simp [ElfFile.dynamic,h,selected w,Ne.symm r.distinct]

theorem symbols : f.dynsym = e.dynsym := by
  unfold ElfFile.dynsym
  rw [show f.dynsymIdx = e.dynsymIdx from types r w _]
  cases idx : e.dynsymIdx with
  | none => rfl
  | some i =>
    by_cases hi : i < e.sections.size
    · let k : Fin e.sections.size := ⟨i,hi⟩
      rw [selected w k,oldSelected k]
      by_cases pool : k = g.pool
      · rw [if_pos pool,(congrArg (fun j : Fin e.sections.size => e.sections[j].content) pool).trans r.poolContent]
      · rw [if_neg pool]
        by_cases dyn : k = g.dynamic
        · rw [if_pos dyn,(congrArg (fun j : Fin e.sections.size => e.sections[j].content) dyn).trans r.dynContent]
        · rw [if_neg dyn]
    · simp [ElfFile.contentAt,w.ns,hi]

/-- Properties of the predicted array of rows, computed from the source.
This argument concerns the prepared semantic value before serialization. -/
structure Entries (rows : Array DynEntry) (pool : StringTable) : Prop where
  terminated : ∃ h : 0 < rows.size, (rows[rows.size-1]'(by omega)).tag = DynTag.null ∧
    ∀ (i : Nat) (hi : i < rows.size), (rows[i]'hi).tag = DynTag.null → i = rows.size-1
  back : rows.back?.any (fun v => decide (v.tag = DynTag.null)) = true
  refs : ∀ (i : Nat) (hi : i < rows.size), (rows[i]'hi).isStringRef = true → (rows[i]'hi).value.toNat < pool.bytes.size

/-- Transfer all eight actual parser clauses. All validity facts about the
changed rows concern their predicted value, without pre-validating any output. -/
theorem valid (source : e.IsValid) (own : Entries b q) (poolWf : q.WellFormed)
    (longer : p.bytes.size ≤ q.bytes.size) : f.IsValid := by
  obtain ⟨oldStr,newStr,newDyn⟩ := tables r w
  constructor
  · simpa only [ElfFile.headerCountsConsistent,w.header,w.ns,w.np] using source.header_counts
  · intro h
    have hu : 0 < e.sections.size := (lt_of_lt_of_eq h w.ns)
    rw [kind r w 0 h hu]
    exact source.sections_wf hu
  · have old := source.strtabs_wf
    unfold ElfFile.strtabsWellFormed at old ⊢
    rw [Array.all_eq_true] at old ⊢
    intro i h
    let j : Fin e.sections.size := ⟨i,(lt_of_lt_of_eq h w.ns)⟩
    unfold ElfFile.Section.strtabWellFormedB
    rw [w.content j]
    by_cases hp : j = g.pool
    · simpa [hp] using poolWf
    · by_cases hd : j=g.dynamic
      · rw [if_neg hp,if_pos hd]
      · simpa only [if_neg hp,if_neg hd] using old j j.isLt
  · constructor
    · intro ds h
      cases Option.some.inj (h.symm.trans newDyn)
      exact own.terminated
    · intro ds st h i
      cases Option.some.inj (h.symm.trans newDyn)
      cases Option.some.inj (i.symm.trans newStr)
      exact own.refs
  · intro syms ds sy st i hi
    cases Option.some.inj (st.symm.trans newStr)
    exact Nat.lt_of_lt_of_le (source.dynsym_wf syms p ((symbols r w).symm.trans sy) oldStr i hi) longer
  · have old := source.content_wf
    unfold ElfFile.sectionsContentWellFormed at old ⊢
    rw [Array.all_eq_true] at old ⊢
    intro i h
    let j : Fin e.sections.size := ⟨i,(lt_of_lt_of_eq h w.ns)⟩
    simp only [ElfFile.Section.contentWellFormedB,decide_eq_true_eq]
    rw [w.content j]
    by_cases hp : j = g.pool
    · simpa only [if_pos hp] using poolWf
    · by_cases hd : j=g.dynamic
      · simpa only [if_neg hp,if_pos hd] using own.back
      · simpa only [if_neg hp,if_neg hd,ElfFile.Section.contentWellFormedB,decide_eq_true_eq] using old j j.isLt
  · have old := source.types_distinct
    have keep (ty : ShType) (t : e.typeUniqueAt ty) : f.typeUniqueAt ty := by
      intro i hi j hj ti tj
      have si := lt_of_lt_of_eq hi w.ns
      have sj := lt_of_lt_of_eq hj w.ns
      exact t i si j sj ((kind r w i hi si).symm.trans ti) ((kind r w j hj sj).symm.trans tj)
    obtain ⟨a,b,c,d,v,z⟩ := old
    exact ⟨keep _ a,keep _ b,keep _ c,keep _ d,keep _ v,keep _ z⟩
  · have old := source.names_unique
    unfold ElfFile.namedSectionsUnique at old ⊢
    rw [sameNames r w]
    split at old
    · trivial
    · rename_i st eq
      have keep (nm : ByteArray) (one : e.nameUniqueAt st nm) : f.nameUniqueAt st nm := by
        intro i hi j hj ni nj
        let ii : Fin e.sections.size := ⟨i,(lt_of_lt_of_eq hi w.ns)⟩
        let jj : Fin e.sections.size := ⟨j,(lt_of_lt_of_eq hj w.ns)⟩
        rw [w.name ii] at ni
        rw [w.name jj] at nj
        exact one ii ii.isLt jj jj.isLt ni nj
      exact ⟨keep _ old.1,keep _ old.2⟩

end PayloadRows
end Patchelf.Research.ProductionInsertion
