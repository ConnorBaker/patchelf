import Patchelf.Elf.Encoder
namespace Patchelf.Research.PoolFactor
open Elf Elf.Encoder

theorem read_splice (bs w : ByteArray) (off r : Nat)
    (fit : off+w.size ≤ bs.size) (hr : r < bs.size) :
    Reader.readU8 (splice bs off w) r =
      if off ≤ r ∧ r < off+w.size then Reader.readU8 w (r-off) else Reader.readU8 bs r := by
  split
  · next h => exact Reader.readU8_splice_at_off_inside bs off w fit r h.1 h.2
  · next h => exact Reader.readU8_splice_disjoint bs off w fit r hr (by omega)

private theorem bytes_ext (a b : ByteArray) (size : a.size=b.size)
    (lanes : ∀ r, r<a.size → Reader.readU8 a r=Reader.readU8 b r) : a=b := by
  apply ByteArray.ext_getElem size
  intro i ha hb
  simpa only [Reader.readU8_eq_getElem a i ha,Reader.readU8_eq_getElem b i hb] using lanes i ha

theorem splice_commute (bs a b : ByteArray) (p q : Nat)
    (ha : p+a.size ≤ bs.size) (hb : q+b.size ≤ bs.size)
    (apart : p+a.size ≤ q ∨ q+b.size ≤ p) :
    splice (splice bs p a) q b = splice (splice bs q b) p a := by
  apply bytes_ext _ _ (by simp)
  intro r hr
  simp only [splice_size] at hr
  rw [read_splice (splice bs p a) b q r (by simpa using hb) (by simpa using hr),
      read_splice (splice bs q b) a p r (by simpa using ha) (by simpa using hr),
      read_splice _ _ _ _ ha hr,read_splice _ _ _ _ hb hr]
  by_cases x : p ≤ r ∧ r < p+a.size
  · have y : ¬ (q ≤ r ∧ r < q+b.size) := by omega
    simp [x,y]
  · simp [x]

theorem splice_inside (bs whole patch : ByteArray) (p ix : Nat)
    (fit : p+whole.size ≤ bs.size) (inside : ix+patch.size ≤ whole.size) :
    splice (splice bs p whole) (p+ix) patch = splice bs p (splice whole ix patch) := by
  apply bytes_ext _ _ (by simp)
  intro r hr
  simp only [splice_size] at hr
  rw [read_splice _ _ _ _ (by simp;omega) (by simpa using hr)]
  rw [read_splice bs (splice whole ix patch) p r (by simpa using fit) hr]
  rw [read_splice bs whole p r fit hr]
  by_cases x : p ≤ r ∧ r < p+whole.size
  · rw [if_pos x,read_splice whole patch ix (r-p) inside (by omega)]
    by_cases y : p+ix ≤ r ∧ r < p+ix+patch.size
    · have z : ix ≤ r-p ∧ r-p < ix+patch.size := by omega
      have ny : ¬ p + (ix + patch.size) ≤ r := by omega
      simp [x,y,z,ny,Nat.sub_sub,Nat.add_assoc]
    · have z : ¬ (ix ≤ r-p ∧ r-p < ix+patch.size) := by omega
      simp [y,z,x]
  · have y : ¬ (p+ix ≤ r ∧ r < p+ix+patch.size) := by omega
    simp [x,y]

@[simp] theorem step_size (bs : ByteArray) (s : Section) :
    (sectionFoldStep bs s).size = bs.size := by
  unfold sectionFoldStep; split <;> simp
@[simp] theorem fold_size (ss : List Section) (bs : ByteArray) :
    (ss.foldl sectionFoldStep bs).size = bs.size := by
  induction ss generalizing bs with
  | nil => rfl
  | cons s ss ih => simp only [List.foldl_cons,ih,step_size]

def Separated (total pos len : Nat) (s : Section) : Prop :=
  s.type = .SHT_NOBITS ∨ s.type = .SHT_NULL ∨
    (s.offset.val+s.writeContent.size ≤ total ∧
      (s.offset.val+s.writeContent.size ≤ pos ∨ pos+len ≤ s.offset.val))

theorem fold_commute (ss : List Section) (bs patch : ByteArray) (pos : Nat)
    (fit : pos+patch.size ≤ bs.size)
    (separate : ∀ s ∈ ss, Separated bs.size pos patch.size s) :
    ss.foldl sectionFoldStep (splice bs pos patch) =
      splice (ss.foldl sectionFoldStep bs) pos patch := by
  induction ss generalizing bs with
  | nil => rfl
  | cons s ss ih =>
    have step : sectionFoldStep (splice bs pos patch) s =
        splice (sectionFoldStep bs s) pos patch := by
      unfold sectionFoldStep
      split
      · rfl
      · next active =>
        rcases separate s (by simp) with skip | skip | ⟨bound,apart⟩
        · exact False.elim (active (Or.inl skip))
        · exact False.elim (active (Or.inr skip))
        · exact splice_commute bs patch s.writeContent pos s.offset.val fit bound (by omega)
    simp only [List.foldl_cons,step]
    apply ih (sectionFoldStep bs s) (by simpa using fit)
    intro t ht
    simpa only [step_size] using separate t (by simp [ht])

/-- A single active section replacement is a physical patch when later writes
    cannot cover that patch. Earlier writes and metadata may overlap it. -/
theorem fold_replace (front back : List Section) (old new : Section)
    (bs patch : ByteArray) (ix : Nat)
    (oldActive : ¬ (old.type = .SHT_NOBITS ∨ old.type = .SHT_NULL))
    (newActive : ¬ (new.type = .SHT_NOBITS ∨ new.type = .SHT_NULL))
    (offset : new.offset = old.offset)
    (payload : new.writeContent = splice old.writeContent ix patch)
    (fit : old.offset.val + old.writeContent.size ≤ bs.size)
    (inside : ix+patch.size ≤ old.writeContent.size)
    (separate : ∀ s ∈ back, Separated bs.size (old.offset.val+ix) patch.size s) :
    (front ++ new :: back).foldl sectionFoldStep bs =
      splice ((front ++ old :: back).foldl sectionFoldStep bs)
        (old.offset.val+ix) patch := by
  simp only [List.foldl_append,List.foldl_cons]
  have nested := splice_inside (front.foldl sectionFoldStep bs)
    old.writeContent patch old.offset.val ix (by simpa using fit) inside
  have step : sectionFoldStep (front.foldl sectionFoldStep bs) new =
      splice (sectionFoldStep (front.foldl sectionFoldStep bs) old)
        (old.offset.val+ix) patch := by
    simp only [sectionFoldStep,if_neg oldActive,if_neg newActive,offset,payload]
    exact nested.symm
  rw [step]
  apply fold_commute
  · simp only [step_size,fold_size]; omega
  · intro s hs
    simpa only [step_size,fold_size] using separate s hs

theorem encode_replace (e out : ElfFile) (front back : List Section)
    (old new : Section) (patch : ByteArray) (ix : Nat)
    (oldSections : e.sections.toList = front ++ old :: back)
    (newSections : out.sections.toList = front ++ new :: back)
    (header : out.header=e.header) (phdrs : out.phdrs=e.phdrs)
    (shdr : toShdr new=toShdr old)
    (sameType : new.type=old.type) (sameSize : new.encodedSize=old.encodedSize)
    (offset : new.offset=old.offset)
    (active : ¬ (old.type = .SHT_NOBITS ∨ old.type = .SHT_NULL))
    (payload : new.writeContent=splice old.writeContent ix patch)
    (fit : old.offset.val+old.writeContent.size ≤ encodedFileSize e)
    (inside : ix+patch.size ≤ old.writeContent.size)
    (separate : ∀ s ∈ back, Separated (encodedFileSize e) (old.offset.val+ix) patch.size s) :
    encodeBody out = splice (encodeBody e) (old.offset.val+ix) patch := by
  have count : out.sections.size=e.sections.size := by
    have h := congrArg List.length oldSections
    have h' := congrArg List.length newSections
    simp only [Array.length_toList,List.length_append,List.length_cons] at h h'
    omega
  have maps : out.sections.map toShdr=e.sections.map toShdr := by
    apply Array.toList_inj.mp
    simp only [Array.toList_map,oldSections,newSections,List.map_append,List.map_cons,shdr]
  have total : encodedFileSize out=encodedFileSize e := by
    unfold encodedFileSize
    simp only [← Array.foldl_toList]
    simp only [header,phdrs,count,oldSections,newSections,
      List.foldl_append,List.foldl_cons,sameType,sameSize,offset]
  rw [encodeBody_eq out,encodeBody_eq e]
  simp only [header,phdrs,maps,total,← Array.foldl_toList,oldSections,newSections]
  apply fold_replace front back old new _ patch ix active
    (by simpa only [sameType] using active) offset payload
  · simpa only [splice_size,zeroBytes_size] using fit
  · exact inside
  · simpa only [splice_size,zeroBytes_size] using separate

/-- The production section updater, not a shadow file writer. -/
theorem encode_strtab (e : ElfFile) (i ix : Nat) (st : StringTable)
    (patch : ByteArray) (hi : i<e.sections.size)
    (content : (e.sections[i]'hi).content = .strtab st)
    (fit : (e.sections[i]'hi).offset.val+st.bytes.size ≤ encodedFileSize e)
    (inside : ix+patch.size ≤ st.bytes.size)
    (separate : ∀ s ∈ e.sections.toList.drop (i+1),
      Separated (encodedFileSize e) ((e.sections[i]'hi).offset.val+ix) patch.size s) :
    encodeBody (e.updateSectionContent i (.strtab ⟨splice st.bytes ix patch⟩)) =
      splice (encodeBody e) ((e.sections[i]'hi).offset.val+ix) patch := by
  let old := e.sections[i]'hi
  let new : Section := {old with content := .strtab ⟨splice st.bytes ix patch⟩}
  have splitOld : e.sections.toList =
      e.sections.toList.take i ++ old :: e.sections.toList.drop (i+1) := by
    have h : i<e.sections.toList.length := by simpa using hi
    have hs := List.take_append_drop i e.sections.toList
    rw [List.drop_eq_getElem_cons h] at hs
    simpa only [Array.getElem_toList] using hs.symm
  apply encode_replace e _ _ _ old new patch ix splitOld
  · rw [ElfFile.updateSectionContent_sections _ _ _ hi,Array.toList_set,
      List.set_eq_take_append_cons_drop,if_pos (by simpa using hi)]
  · simp
  · simp
  · simp [new,old,toShdr,Section.type,Section.shdrSize,Section.encodedSize,content,SectionContent.type]
  · simp [new,old,Section.type,content,SectionContent.type]
  · simp [new,old,Section.encodedSize,content]
  · rfl
  · simp [old,Section.type,content,SectionContent.type,Layout.ShType.SHT_STRTAB,
      Layout.ShType.SHT_NOBITS,Layout.ShType.SHT_NULL]
  · simp [new,old,Section.writeContent,content]
  · simpa [old,Section.writeContent,content] using fit
  · simpa [old,Section.writeContent,content] using inside
  · exact separate

end Patchelf.Research.PoolFactor
