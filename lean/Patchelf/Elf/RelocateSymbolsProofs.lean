module
public import Patchelf.Elf.RelocateSymbols
public import Patchelf.Elf.SectionOps
@[expose] public section
namespace Patchelf.Elf.RelocateSymbols
open Layout ElfFile

/-- A defined, allocated non-TLS symbol keeps its section occurrence and
    displacement when that occurrence moves. The width bound excludes wire wrap. -/
theorem normal_referent {before after : ElfFile} {names : Option StringTable} (s : Symbol) (old moved : Patchelf.Elf.Section)
    (positive : 0 < s.st_shndx.toNat) (ordinary : s.st_shndx.toNat < 0xff00)
    (notTLS : s.st_info.toNat % 16 ≠ 6)
    (src : before.sections[s.st_shndx.toNat]? = some old)
    (dst : after.sections[s.st_shndx.toNat]? = some moved)
    (allocated : old.flags &&& 2 ≠ 0) (changed : old.addr ≠ moved.addr)
    (owned : (s.st_info.toNat % 16 = 3 ∧ s.st_value.toNat = old.addr.val) ∨
      (old.addr.val ≤ s.st_value.toNat ∧ s.st_value.toNat < old.addr.val + old.shdrSize))
    (fits : moved.addr.val + (s.st_value.toNat-old.addr.val) < 2^64)
    (extent : s.st_value.toNat-old.addr.val + s.st_size.toNat ≤ moved.shdrSize) :
    (value before after names s).toNat = moved.addr.val + (s.st_value.toNat-old.addr.val) ∧
    (value before after names s).toNat + s.st_size.toNat ≤ moved.addr.val + moved.shdrSize := by
  have exactValue : (value before after names s).toNat = moved.addr.val + (s.st_value.toNat-old.addr.val) := by
    simp [value,SectionDisplacement.inOwner,positive,ordinary,notTLS,src,dst,allocated,changed,owned,Nat.mod_eq_of_lt fits]
  exact ⟨exactValue,by omega⟩

/-- The absolute OBJECT symbol named _DYNAMIC follows the selected dynamic
    section only when its linked string table and original value identify it. -/
theorem absolute_dynamic {before after : ElfFile} {names : Option StringTable} (s : Symbol) (i : Nat) (old moved : Patchelf.Elf.Section)
    (abs : s.st_shndx = 0xfff1) (obj : s.st_info.toNat % 16 = 1)
    (linked : names.bind (fun st : StringTable => st.lookup s.st_name.toNat) = some "_DYNAMIC".toUTF8)
    (idx : before.dynamicIdx = some i) (src : before.sections[i]? = some old)
    (dst : after.sections[i]? = some moved) (addressEq : s.st_value.toNat = old.addr.val)
    (fits : moved.addr.val < 2^64) : (value before after names s).toNat = moved.addr.val := by
  unfold value
  simp [abs,obj,linked,idx,src,dst,addressEq,Nat.mod_eq_of_lt fits]

/-- Each record's name, info, visibility, section index and size keep their exact bytes. -/
theorem bytes_nonvalue {input : ByteArray} (i : Nat) (hi : i < input.size)
    (outside : i % 24 < 8 ∨ 16 ≤ i % 24) :
    (bytes b e names input)[i]'(by simpa using hi) = input[i] := by
  have outside' : ¬ (8 ≤ i % 24 ∧ i % 24 < 16) := by omega
  unfold bytes
  split
  · rfl
  · simp only [ByteArray.getElem_eq_getElem_data,Array.getElem_mapIdx,Bool.and_eq_true,
      decide_eq_true_eq, outside',↓reduceIte]
    rfl

/-- A complete row's value field is the little-endian encoding of its selected value. -/
theorem bytes_value {input : ByteArray} (complete : input.size % 24 = 0) (i : Nat) (hi : i < input.size)
    (lo : 8 ≤ i % 24) (up : i % 24 < 16) :
    (bytes b e names input)[i]'(by simpa using hi) =
      ((value b e names (Decode.decodeSym input (i/24*24))) >>> (8*(i%24-8)).toUInt64).toUInt8 := by
  have bound : i/24 < input.size/24 := by omega
  simp [bytes,complete,ByteArray.getElem_eq_getElem_data,lo,up,bound]

-- A static table's raw bytes can change. Its section coordinates and the
-- typed observers used by the dynamic parser and encoder remain invariant.
local macro "repair_cases" s:term : tactic => `(tactic|
  (obtain ⟨_,_,_,_,_,_,_,_,content⟩ := $s
   cases content <;> simp only [repairSection] <;> first | rfl | split <;> rfl))

@[simp] theorem repair_type (s : Patchelf.Elf.Section) : (repairSection b e s).type = s.type := by repair_cases s
@[simp] theorem repair_offset (s : Patchelf.Elf.Section) : (repairSection b e s).offset = s.offset := by repair_cases s
@[simp] theorem repair_name (s : Patchelf.Elf.Section) : (repairSection b e s).name = s.name := by repair_cases s
@[simp] theorem repair_encodedSize (s : Patchelf.Elf.Section) : (repairSection b e s).encodedSize = s.encodedSize := by
  obtain ⟨_,_,_,_,_,_,_,_,content⟩ := s
  cases content <;> simp only [repairSection] <;> first | rfl | (try split) <;> simp [Patchelf.Elf.Section.encodedSize]
@[simp] theorem repair_shdrSize (s : Patchelf.Elf.Section) : (repairSection b e s).shdrSize = s.shdrSize := by
  obtain ⟨_,_,_,_,_,_,_,_,content⟩ := s
  cases content <;> simp only [repairSection] <;> first | rfl | (try split) <;>
    simp [Patchelf.Elf.Section.shdrSize,Patchelf.Elf.Section.encodedSize]
@[simp] theorem repair_strtabWF (s : Patchelf.Elf.Section) :
    ElfFile.Section.strtabWellFormedB (repairSection b e s) = ElfFile.Section.strtabWellFormedB s := by repair_cases s
@[simp] theorem repair_contentWF (s : Patchelf.Elf.Section) :
    ElfFile.Section.contentWellFormedB (repairSection b e s) = ElfFile.Section.contentWellFormedB s := by repair_cases s

@[simp] theorem sections_size (b e : ElfFile) : (apply b e).sections.size = e.sections.size := by simp [apply]
@[simp] theorem header (b e : ElfFile) : (apply b e).header = e.header := rfl
@[simp] theorem phdrs (b e : ElfFile) : (apply b e).phdrs = e.phdrs := rfl
@[simp] theorem row (i : Nat) (h : i < (apply b e).sections.size) :
    ((apply b e).sections[i]'h) = repairSection b e (e.sections[i]'(by simpa only [sections_size] using h)) := by
  simp [apply]

theorem content_of_not_symtab (s : Patchelf.Elf.Section) (notSym : s.type ≠ ShType.SHT_SYMTAB)
    (notDyn : s.type ≠ ShType.SHT_DYNSYM) :
    (repairSection b e s).content = s.content := by
  obtain ⟨_,_,_,_,_,_,_,_,content⟩ := s
  cases content <;> simp only [repairSection] <;> first | rfl | split | exact False.elim (notDyn rfl)
  · rename_i yes
    have := (Bool.and_eq_true_iff.mp yes).1
    exact False.elim (notSym (beq_iff_eq.mp this))
  · rfl

theorem observe_content (s : Patchelf.Elf.Section) (view : SectionContent → α)
    (raw : ∀ ty hk x y, view (.raw ty hk x) = view (.raw ty hk y))
    (dyn : ∀ x y, view (.dynsym x) = view (.dynsym y)) :
    view (repairSection b e s).content = view s.content := by
  obtain ⟨_,_,_,_,_,_,_,_,content⟩ := s
  cases content <;> simp only [repairSection] <;> first | rfl | apply dyn | split <;> first | rfl | apply raw

@[simp] theorem type_index (ty : ShType) : (apply b e).findUniqueTypeIdx ty = e.findUniqueTypeIdx ty := by
  apply firstIdxWhereIn_congr <;> simp
@[simp] theorem shstrtab : (apply b e).shstrtab = e.shstrtab := by
  unfold ElfFile.shstrtab
  simp only [header,sections_size]
  split
  · simp only [row]
    exact observe_content (b := b) (e := e) e.sections[e.header.shstrndx.toNat]
      (fun (c : SectionContent) => match c with | .strtab x => some x | _ => none) (by intros; rfl) (by intros; rfl)
  · rfl
@[simp] theorem name_index (name : ByteArray) : (apply b e).findIdxByName name = e.findIdxByName name := by
  unfold ElfFile.findIdxByName; rw [shstrtab]; split
  · rfl
  · apply firstIdxWhereIn_congr <;> simp

/-- A field reader which ignores raw payload bytes reuses the actual selected index. -/
theorem read_at (idx : Option Nat) (view : Option SectionContent → α)
    (raw : ∀ ty hk x y, view (some (.raw ty hk x)) = view (some (.raw ty hk y)))
    (dyn : ∀ x y, view (some (.dynsym x)) = view (some (.dynsym y))) :
    view ((apply b e).contentAt idx) = view (e.contentAt idx) := by
  cases idx with
  | none => rfl
  | some i =>
    simp only [ElfFile.contentAt,Option.bind_some,sections_size]
    split <;> first | rfl | simp only [row]; exact observe_content _ (fun c => view (some c)) raw dyn

@[simp] theorem dynamic : (apply b e).dynamic = e.dynamic := by
  unfold ElfFile.dynamic ElfFile.dynamicIdx; rw [type_index]
  exact read_at (b := b) (e := e) e.dynamicIdx
    (fun c => match c with | some (.dynamic x) => some x | _ => none) (by intros; rfl) (by intros; rfl)

@[simp] theorem dynstr : (apply b e).dynstr = e.dynstr := by
  unfold ElfFile.dynstr ElfFile.dynstrIdx; rw [name_index]
  exact read_at (b := b) (e := e) e.dynstrIdx
    (fun c => match c with | some (.strtab x) => some x | _ => none) (by intros; rfl) (by intros; rfl)

theorem dynsym_section (s : Patchelf.Elf.Section) :
    (match some (repairSection b e s).content with | some (.dynsym rows) => some rows | _ => none) =
    (match s.content with | .dynsym rows => some (symbolRows b e s rows) | _ => none) := by
  obtain ⟨_,_,_,_,_,_,_,_,content⟩ := s
  cases content <;> simp only [repairSection] <;> first | rfl | (split <;> rename_i h <;> split at h <;> first | rfl | cases h)

/-- Both actual lookups elect the same source section occurrence, including the absent case. -/
theorem dynsym_selection (b e : ElfFile) :
    (e.dynsym = none ∧ (apply b e).dynsym = none) ∨
    ∃ (i : Nat) (hi : i < e.sections.size) (old : Array Symbol), e.dynsymIdx = some i ∧
      e.sections[i].content = .dynsym old ∧ e.dynsym = some old ∧
      (apply b e).dynsym = some (symbolRows b e e.sections[i] old) := by
  cases idx : e.findUniqueTypeIdx ShType.SHT_DYNSYM with
  | none => left; simp [ElfFile.dynsym,ElfFile.dynsymIdx,type_index,idx,ElfFile.contentAt]
  | some i =>
    by_cases hi : i < e.sections.size
    · have observed := dynsym_section (b := b) (e := e) e.sections[i]
      have placed : (apply b e).dynsym = (match e.sections[i].content with
          | .dynsym rows => some (symbolRows b e e.sections[i] rows) | _ => none) := by
        simpa only [ElfFile.dynsym,ElfFile.dynsymIdx,type_index,idx,ElfFile.contentAt,
          Option.bind_some,sections_size,dif_pos hi,row] using observed
      cases hc : e.sections[i].content <;>
        first | exact Or.inl ⟨by simp [ElfFile.dynsym,ElfFile.dynsymIdx,ElfFile.contentAt,idx,hi,hc],by simpa [hc] using placed⟩
              | exact Or.inr ⟨i,hi,_,idx,hc,by simp [ElfFile.dynsym,ElfFile.dynsymIdx,ElfFile.contentAt,idx,hi,hc],
                    by simpa [hc] using placed⟩
    · left; simp [ElfFile.dynsym,ElfFile.dynsymIdx,ElfFile.contentAt,type_index,idx,hi]

theorem symbolRows_row (enabled : supported b s = true) (i : Nat) (hi : i < (symbolRows b e s rows).size)
    (hj : i < rows.size) : ((symbolRows b e s rows)[i]'hi) =
      {rows[i]'hj with st_value := value b e (linkedNames b s) (rows[i]'hj)} := by simp [symbolRows,enabled]

@[simp] theorem symbolRows_name (i : Nat) (hi : i < (symbolRows b e s rows).size)
    (hj : i < rows.size) : ((symbolRows b e s rows)[i]'hi).st_name = (rows[i]'hj).st_name := by
  unfold symbolRows; split <;> simp
theorem section_type (i : Nat) (hi : i < (apply b e).sections.size) (hj : i < e.sections.size) :
    ((apply b e).sections[i]'hi).type = (e.sections[i]'hj).type := by simp
theorem section_shdrSize (i : Nat) (hi : i < (apply b e).sections.size) (hj : i < e.sections.size) :
    ((apply b e).sections[i]'hi).shdrSize = (e.sections[i]'hj).shdrSize := by simp
theorem section_encodedSize (i : Nat) (hi : i < (apply b e).sections.size) (hj : i < e.sections.size) :
    ((apply b e).sections[i]'hi).encodedSize = (e.sections[i]'hj).encodedSize := by simp
theorem section_name (i : Nat) (hi : i < (apply b e).sections.size) (hj : i < e.sections.size) :
    ((apply b e).sections[i]'hi).name = (e.sections[i]'hj).name := by simp

theorem valid (h : e.IsValid) : (apply b e).IsValid := by
  obtain ⟨counts,sections,strs,dy,sy,contents,types,names⟩ := h
  constructor
  · simpa [ElfFile.headerCountsConsistent] using counts
  · simpa [ElfFile.sectionsWellFormed] using sections
  · unfold ElfFile.strtabsWellFormed at strs ⊢
    rw [Array.all_eq_true] at strs ⊢
    simpa using strs
  · simpa [ElfFile.dynamicWellFormed,ElfFile.dynamicTerminated,ElfFile.dynamicStringRefsValid] using dy
  · intro rows ds read strings i hi
    rcases dynsym_selection b e with ⟨_,noneRead⟩ | ⟨k,hk,old,_,_,oldRead,newRead⟩
    · simp [noneRead] at read
    cases Option.some.inj (read.symm.trans newRead)
    have bound : i < old.size := by simpa only [symbolRows_size] using hi
    simpa only [symbolRows_name i hi bound] using
      sy old ds oldRead (by simpa using strings) i bound
  · unfold ElfFile.sectionsContentWellFormed at contents ⊢
    rw [Array.all_eq_true] at contents ⊢
    simpa using contents
  · simpa [ElfFile.sectionsAtDistinctTypes,ElfFile.typeUniqueAt] using types
  · unfold ElfFile.namedSectionsUnique at names ⊢
    rw [shstrtab]
    split at names
    · trivial
    · simpa [ElfFile.nameUniqueAt] using names

theorem loadable (h : e.IsLoadable) : (apply b e).IsLoadable := by
  refine ⟨valid h.toIsValid,?_,?_,?_,h.segment_congruent⟩
  · simpa [ElfFile.sectionsNonOverlapping] using h.sections_nonoverlapping
  · have interp := h.pt_interp_agrees
    unfold ElfFile.ptInterpAgreement ElfFile.interpIdx at interp ⊢
    rw [name_index]
    split at interp
    · trivial
    · simpa using interp
  · have dyn := h.pt_dynamic_agrees
    unfold ElfFile.ptDynamicAgreement ElfFile.dynamicIdx at dyn ⊢
    rw [type_index]
    split at dyn
    · trivial
    · simpa using dyn

theorem disjoint (h : e.spliceRegionsDisjoint) : (apply b e).spliceRegionsDisjoint := by
  refine ⟨?_,h.hdr_phdr_disjoint,?_,?_,?_,?_,?_⟩
  · simpa [ElfFile.sectionsNonOverlapping] using h.sections_disjoint
  · simpa [ElfFile.headerShdrDisjoint] using h.hdr_shdr_disjoint
  · simpa [ElfFile.phdrShdrDisjoint] using h.phdr_shdr_disjoint
  · simpa [ElfFile.headerSectionDisjoint] using h.hdr_sec_disjoint
  · simpa [ElfFile.phdrSectionDisjoint] using h.phdr_sec_disjoint
  · simpa [ElfFile.shdrSectionDisjoint] using h.shdr_sec_disjoint
end Patchelf.Elf.RelocateSymbols
