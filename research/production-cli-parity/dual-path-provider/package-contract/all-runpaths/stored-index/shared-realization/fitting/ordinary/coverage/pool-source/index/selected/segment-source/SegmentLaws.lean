import CleanTyped
open Patchelf Elf ClassView MappedPathSet PoolSource I386Image

namespace SegmentGeometry

/-- The same native interpretation as parseImage once its file header has been read. -/
def decoded (bs : ByteArray) (h : ElfHeader) : ElfFile :=
  ⟨h,Decode.decodePhdrs bs h.phoff.val h.phnum.toNat,
    sectionsFromShdrs bs (Decode.decodeShdrs bs h.shoff.val h.shnum.toNat)⟩

theorem original (src : ByteArray) (head : Parse.parseHeader src=.ok h) :
    parseImage src=.ok (decoded src h) := by simp [parseImage,head,decoded,pure,bind,Except.bind,Except.pure]

theorem ofParse (src : ByteArray) (head : Parse.parseHeader src=.ok h) (parsed : parse src=.ok pe) :
    pe.elf=decoded src h := by
  unfold parse at parsed
  rw [original _ head] at parsed
  simp only [bind,Except.bind] at parsed
  split at parsed
  · cases parsed; rfl
  · repeat' split at parsed
    all_goals contradiction

theorem target (r : Moved.Result src raw) (head : Parse.parseHeader src=.ok h)
    (fits : CleanTyped.Fits src.size h) (keep : r.file.window ⟨0,64⟩=src.extract 0 64) :
    CleanTyped.image r.file h=decoded r.clean h := by
  have size : r.clean.size=src.size := by rw [r.clean_eq,StoredNeeded.emit_size]
  have hi := (CleanTyped.interpreted r h head fits keep).1
  rw [r.fileActual] at keep
  exact Except.ok.inj (hi.symm.trans (original _ ((Parse.header_frame size keep).trans head)))

/-- Preserve just the selected scalar's original bytes. An agreeing overlapping write is permitted. -/
def Kept (b : SourceReads.File) (src : ByteArray) (pos len : Nat) : Prop :=
  b.window ⟨pos,len⟩ = src.extract pos (pos+len)
instance : Decidable (Kept b src pos len) := inferInstanceAs (Decidable (_ = _))

/-- Zero overlap proves the common case without loading either projected fields
or the original payload. Overlaps use the effective first assignment at each byte. -/
def Preserves (src : ByteArray) (ws : StoredNeeded.Words) (p n : Nat) : Prop :=
  p+n≤src.size ∧ ((∀ w ∈ ws, w.1.pos+w.2.size≤p ∨ p+n≤w.1.pos) ∨
    ∀ i : Fin n, (StoredNeeded.assigned ws (p+i.val)).all (fun b => src[p+i.val]?==some b))
instance : Decidable (Preserves src ws p n) := by unfold Preserves; infer_instance

private theorem applies (r : Moved.Result src raw) (granted : Preserves src r.combinedWords p n) :
    Kept r.file src p n := by
  rw [r.fileActual,r.clean_eq]
  obtain ⟨fit,dis|agrees⟩ := granted
  · exact Staged.unchanged src _ ⟨p,n⟩ fit dis
  · apply (ByteArray.extract_eq_extract_iff_getElem (by simpa using fit) fit).2
    intro j hj
    have bound : p+j<src.size := by omega
    have hb : p+j<(StoredNeeded.emit src r.combinedWords).size := by simpa using bound
    have hs := getElem?_pos src (p+j) bound
    have ht := getElem?_pos (StoredNeeded.emit src r.combinedWords) (p+j) hb
    have eq := PoolIndex.byte_image src r.combinedWords (p+j)
    rw [PoolIndex.byte,hs,ht,Option.map_some] at eq
    have same := agrees ⟨j,hj⟩
    cases val : StoredNeeded.assigned r.combinedWords (p+j) with
    | none => simpa only [val,Option.getD_none,Option.some.injEq] using eq.symm
    | some x =>
      simp only [val,Option.all_some,beq_iff_eq,hs,Option.some.injEq] at same
      exact (Option.some.inj eq.symm).trans (by simpa only [val,Option.getD_some] using same.symm)

private theorem kept32 (a b : ByteArray) (pos : Nat) (size : b.size=a.size) (fit : pos+4≤a.size)
    (kept : Kept (SourceReads.actual b) a pos 4) : Reader.readU32 b pos = Reader.readU32 a pos := by
  simpa only [Nat.add_zero] using (readU32_extract_eq b pos 4 0 (by decide) (size ▸ fit)).trans
    ((congrArg (Reader.readU32 · 0) kept).trans (readU32_extract_eq a pos 4 0 (by decide) fit).symm)

private theorem kept64 (a b : ByteArray) (pos : Nat) (size : b.size=a.size) (fit : pos+8≤a.size)
    (kept : Kept (SourceReads.actual b) a pos 8) : Reader.readU64 b pos = Reader.readU64 a pos := by
  simpa only [Nat.add_zero] using (readU64_extract_eq b pos 8 0 (by decide) (size ▸ fit)).trans
    ((congrArg (Reader.readU64 · 0) kept).trans (readU64_extract_eq a pos 8 0 (by decide) fit).symm)

private abbrev ph (h : ElfHeader) (i : Nat) := h.phoff.val + i*56
private abbrev sh (h : ElfHeader) (i : Nat) := h.shoff.val + i*64
private abbrev oldKind (src : ByteArray) (h : ElfHeader) (i : Nat) := (Decode.decodePhdr src (ph h i)).type

/-- Program kind selects the reader. LOAD consumes offset, vaddr and alignment;
    INTERP and DYNAMIC consume offset. -/
def Program (fixed : Nat → Nat → Prop) (src : ByteArray) (h : ElfHeader) (i : Nat) : Prop :=
  let p := ph h i
  let k := oldKind src h i
  fixed p 4 ∧
  (k=Layout.PhType.PT_LOAD → fixed (p+8) 8 ∧ fixed (p+16) 8 ∧ fixed (p+48) 8) ∧
  (k=Layout.PhType.PT_INTERP ∨ k=Layout.PhType.PT_DYNAMIC → fixed (p+8) 8)
instance [∀ p n, Decidable (fixed p n)] : Decidable (Program fixed src h i) := by unfold Program; infer_instance

private theorem widen (agree : ∀ p n, fixed p n → other p n) (k : Program fixed src h i) :
    Program other src h i := ⟨agree _ _ k.1,fun l => ⟨agree _ _ (k.2.1 l).1,
    agree _ _ (k.2.1 l).2.1,agree _ _ (k.2.1 l).2.2⟩,fun l => agree _ _ (k.2.2 l)⟩

private theorem phrow (file : ByteArray) (h : ElfHeader) (hi : i<(decoded file h).phdrs.size) :
    (decoded file h).phdrs[i] = Decode.decodePhdr file (ph h i) := by
  simp [decoded,Decode.decodePhdrs_getElem,ph]

private theorem secrow (file : ByteArray) (h : ElfHeader) (hi : i<(decoded file h).sections.size) :
    (decoded file h).sections[i] = sectionFromShdr file (Decode.decodeShdr file (sh h i)) := by
  simp [decoded,sectionsFromShdrs,Decode.decodeShdrs_getElem,sh]

private theorem kind (a b : ByteArray) (h : ElfHeader) (size : b.size=a.size)
    (fit : CleanTyped.Fits a.size h) (i : Nat) (hi : i<h.phnum.toNat)
    (keep : Program (Kept (SourceReads.actual b) a) a h i) : oldKind b h i = oldKind a h i := by
  have bound : ph h i+4≤a.size := by have := fit.program; dsimp [ph]; omega
  simp only [oldKind,Decode.decodePhdr,Nat.add_zero,kept32 _ _ _ size bound keep.1]

private theorem offset (a b : ByteArray) (h : ElfHeader) (size : b.size=a.size)
    (fit : CleanTyped.Fits a.size h) (i : Nat) (hi : i<h.phnum.toNat)
    (keep : Kept (SourceReads.actual b) a (ph h i+8) 8) :
    (Decode.decodePhdr b (ph h i)).offset=(Decode.decodePhdr a (ph h i)).offset := by
  have bound : ph h i+8+8≤a.size := by have := fit.program; dsimp [ph]; omega
  simp only [Decode.decodePhdr,kept64 _ _ _ size bound keep]

abbrev Agreement (e : ElfFile) (sel : Option Nat) (typ : Layout.PhType) :=
  match sel with
  | none => True
  | some j => ∀ hj : j<e.sections.size, ∀ (i : Nat) (hi : i<e.phdrs.size),
    e.phdrs[i].type=typ → e.phdrs[i].offset=e.sections[j].offset

theorem agreements (a b : ByteArray) (h : ElfHeader) (size : b.size=a.size)
    (fit : CleanTyped.Fits a.size h) (sel : Option Nat) (typ : Layout.PhType)
    (role : typ=Layout.PhType.PT_INTERP ∨ typ=Layout.PhType.PT_DYNAMIC)
    (program : ∀ i : Fin h.phnum.toNat, Program (Kept (SourceReads.actual b) a) a h i.val)
    (atSection : ∀ j : Fin h.shnum.toNat, sel=some j.val → Kept (SourceReads.actual b) a (sh h j.val+24) 8)
    (old : Agreement (decoded a h) sel typ) : Agreement (decoded b h) sel typ := by
  cases sel with
  | none => trivial
  | some j =>
    intro hj i hi kg
    have pi : i<h.phnum.toNat := by simpa [decoded] using hi
    have sj : j<h.shnum.toNat := by simpa [decoded,sectionsFromShdrs] using hj
    have ax : i<(decoded a h).phdrs.size := by simpa [decoded] using pi
    have bx : j<(decoded a h).sections.size := by simpa [decoded,sectionsFromShdrs] using sj
    rw [phrow _ _ hi] at kg
    have ka := (kind a b h size fit i pi (program ⟨i,pi⟩)).symm.trans kg
    have ang := old bx i ax (by rw [phrow a h ax]; exact ka)
    rw [phrow a h ax,secrow a h bx] at ang
    rw [phrow b h hi,secrow b h hj,offset a b h size fit i pi ((program ⟨i,pi⟩).2.2 (ka ▸ role)),ang]
    have bound : sh h j+24+8≤a.size := by have := fit.readSection; dsimp [sh]; omega
    simp only [sectionFromShdr,Decode.decodeShdr,kept64 _ _ _ size bound (atSection ⟨j,sj⟩ rfl)]

theorem dynamics (a b : ByteArray) (h : ElfHeader) (size : b.size=a.size)
    (fit : CleanTyped.Fits a.size h)
    (kinds : ∀ i : Fin h.shnum.toNat, Kept (SourceReads.actual b) a (sh h i.val+4) 4) :
    (decoded b h).dynamicIdx=(decoded a h).dynamicIdx := by
  apply ElfFile.firstIdxWhereIn_congr _ _ _ (by simp [decoded,sectionsFromShdrs])
  intro i hi hi'
  have si : i<h.shnum.toNat := by simpa [decoded,sectionsFromShdrs] using hi
  have bound : sh h i+4+4≤a.size := by have := fit.readSection; dsimp [sh]; omega
  rw [secrow b h hi,secrow a h hi']
  simp only [sectionFromShdr_type,Decode.decodeShdr,kept32 _ _ _ size bound (kinds ⟨i,si⟩)]

theorem congruence (a b : ByteArray) (h : ElfHeader) (size : b.size=a.size)
    (fit : CleanTyped.Fits a.size h)
    (program : ∀ i : Fin h.phnum.toNat, Program (Kept (SourceReads.actual b) a) a h i.val)
    (old : (decoded a h).segmentCongruence) : (decoded b h).segmentCongruence := by
  intro i hi load
  have pi : i<h.phnum.toNat := by simpa [decoded] using hi
  have ax : i<(decoded a h).phdrs.size := by simpa [decoded] using pi
  rw [phrow b h hi] at load ⊢
  have ka := (kind a b h size fit i pi (program ⟨i,pi⟩)).symm.trans load
  have ang := old i ax (by rw [phrow a h ax]; exact ka)
  rw [phrow a h ax] at ang
  have ⟨off,va,align⟩ := (program ⟨i,pi⟩).2.1 ka
  have bound : ph h i+56 ≤ a.size := by have := fit.program; dsimp [ph]; omega
  simpa only [Decode.decodePhdr,kept64 _ _ _ size (by omega : ph h i+8+8≤a.size) off,
    kept64 _ _ _ size (by omega : ph h i+16+8≤a.size) va,kept64 _ _ _ size (by omega : ph h i+48+8≤a.size) align] using ang
theorem validated (ok : validateImageSections src e = .ok ()) :
    e.ptInterpAgreement ∧ e.ptDynamicAgreement ∧ e.segmentCongruence := by
  unfold validateImageSections validateElfFileWithSupport at ok
  dsimp only at ok
  repeat' split at ok
  all_goals simp_all

/-- The existing original resources imply the same three native predicates.
The caller has already checked the section-name table and name indices. -/
theorem fromPermissions (r : Moved.Result src raw) (head : Parse.parseHeader src=.ok h)
    (fits : CleanTyped.Fits src.size h) (keep : r.file.window ⟨0,64⟩=src.extract 0 64)
    (parsed : parse src=Except.ok pe) (ok : validateImageSections src pe.elf=.ok ())
    (named : (CleanTyped.image r.file h).interpIdx=pe.elf.interpIdx)
    (progs : ∀ i : Fin h.phnum.toNat, Program (Preserves src r.combinedWords) src h i.val)
    (rows : ∀ j : Fin h.shnum.toNat, Preserves src r.combinedWords (sh h j.val+4) 4)
    (coords : ∀ j : Fin h.shnum.toNat, pe.elf.interpIdx=some j.val ∨ pe.elf.dynamicIdx=some j.val →
      Preserves src r.combinedWords (sh h j.val+24) 8) :
    let e := CleanTyped.image r.file h
    e.ptInterpAgreement ∧ e.ptDynamicAgreement ∧ e.segmentCongruence := by
  have orig := validated ok
  rw [ofParse src head parsed] at orig named coords
  have size : r.clean.size=src.size := by rw [r.clean_eq,StoredNeeded.emit_size]
  rw [target r head fits keep] at named ⊢
  have lift {p n} (perm : Preserves src r.combinedWords p n) : Kept (SourceReads.actual r.clean) src p n :=
    r.fileActual ▸ applies r perm
  have framed (i : Fin h.phnum.toNat) := widen (fun _ _ => lift) (progs i)
  refine ⟨?_,?_,congruence _ _ _ size fits framed orig.2.2⟩
  · unfold ElfFile.ptInterpAgreement
    rw [named]
    exact agreements _ _ h size fits _ _ (Or.inl rfl) framed (fun j eq => lift (coords j (Or.inl eq))) orig.1
  · unfold ElfFile.ptDynamicAgreement
    rw [dynamics _ _ _ size fits (fun j => lift (rows j))]
    exact agreements _ _ h size fits _ _ (Or.inr rfl) framed (fun j eq => lift (coords j (Or.inr eq))) orig.2.1
end SegmentGeometry
