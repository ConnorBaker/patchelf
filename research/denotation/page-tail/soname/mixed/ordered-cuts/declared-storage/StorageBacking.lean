import DefaultStorage
open Patchelf Elf CLI ClassView MappedPathSet Encoder
namespace DynamicStorage

def clear (p : Span) (ss : Array Elf.Section) : Bool :=
  !ss.any fun t => t.type != Layout.ShType.SHT_NULL && t.type != Layout.ShType.SHT_NOBITS &&
                    p.overlaps ⟨t.offset.val,t.encodedSize⟩

/-- Existing ordered section writes retain every original backing byte enrolled by this extension. -/
theorem backing (ss : Array Elf.Section) (directory src : ByteArray) (extra orig : Span)
    (same : orig.len=extra.len) (source : orig.within src.size=true)
    (room : extra.within directory.size=true) (allowed : clear extra ss=true) (i : Fin extra.len) :
    Reader.readU8 (ss.foldl sectionFoldStep (splice directory extra.pos (orig.bytes src))) (extra.pos+i) =
      Reader.readU8 src (orig.pos+i) := by
  have hs : orig.pos+orig.len ≤ src.size := of_decide_eq_true source
  have size : (orig.bytes src).size=extra.len := by
    simp only [Span.bytes,ByteArray.size_extract,same];omega
  have out := of_decide_eq_true room
  change extra.pos+extra.len≤directory.size at out
  rw [readU8_sectionFold]
  apply Array.foldl_induction (motive := fun _ x => x=Reader.readU8 src (orig.pos+i))
  · rw [Reader.readU8_splice_at_off_inside _ _ _ (by omega) _ (by omega) (by omega)]
    simpa [Span.bytes,Nat.add_sub_cancel_left] using (readU8_extract_eq src orig.pos orig.len i (by omega) hs).symm
  · intro k byte ih
    have apart : ¬(ss[k].type != Layout.ShType.SHT_NULL && ss[k].type != Layout.ShType.SHT_NOBITS &&
      extra.overlaps ⟨ss[k].offset.val,ss[k].encodedSize⟩) := by
      have h := allowed
      simp only [clear,Bool.not_eq_true',Array.any_eq_false] at h
      exact h k k.isLt
    unfold sectionByte sectionWrite
    split
    · exact ih
    · rename_i typed
      simp only [bne_iff_ne, Bool.and_eq_true, Span.overlaps, decide_eq_true_eq] at apart
      rw [Reader.spliceByte,if_neg]
      · exact ih
      · intro ⟨_,lo,hi⟩
        rw [Section_writeContent_size_eq] at hi
        apply apart
        exact ⟨⟨(fun h => typed (Or.inr h)),(fun h => typed (Or.inl h))⟩,⟨⟨by omega,by omega⟩,by omega⟩,by omega⟩

/-- The typed header edits, original backing, and the encoder's ordered section writes. -/
def emission (src : ByteArray) (layout : ElfFile) (d : Nat) (placed : Elf.Section)
    (extent : Nat) (extra orig : Span) : ByteArray :=
  let descriptor := {toShdr placed with size := ⟨extent⟩}
  let initial := headerWrites layout splice (zeroBytes (encodedFileSize layout))
  let directory := splice initial (layout.header.shoff.val+d*Layout.shdrSize) descriptor.write
  layout.sections.foldl sectionFoldStep (splice directory extra.pos (orig.bytes src))

/-- Sufficient source and geometry resource for the extended branch of the actual encoder. -/
theorem extended (src : ByteArray) (s : PathNameSource) (layout : ElfFile) (d : Nat)
    (old : ClassView.Section) (placed : Elf.Section) (physical : List Span) (objects : List ObjectLocation)
    (source : s.view.sections[d]?=some old) (selected : layout.sections[d]?=some placed)
    (elected : pathObjects src s=.ok objects)
    (enters : (old.kind != 6 || (old.file.len-placed.encodedSize == 0) ||
      !physical.any (Span.mk (old.file.pos+placed.encodedSize) (old.file.len-placed.encodedSize)).overlaps)=false)
    (endAt : Nat) (maximum : dynamicStorageEnd placed.encodedSize (endsAt src s d old.addr objects)=endAt)
    (grows : endAt ≠ placed.encodedSize) (extent : Nat) (aligned : Layout.roundUp endAt Layout.dynEntrySize=extent)
    (extra orig : Span) (dst : extra=⟨placed.offset.val+placed.encodedSize,extent-placed.encodedSize⟩)
    (oldArea : orig=⟨old.file.pos+placed.encodedSize,extra.len⟩)
    (bounds : extent≤old.file.len ∧ orig.within src.size=true ∧ extra.within (encodedFileSize layout)=true)
    (fixed : [⟨0,Layout.ehdrSize⟩,⟨layout.header.phoff.val,layout.phdrs.size*Layout.phdrSize⟩,
      ⟨layout.header.shoff.val,layout.sections.size*Layout.shdrSize⟩].any extra.overlaps=false)
    (safe : clear extra layout.sections=true)
    (move : (extra.pos == orig.pos || orig.bytes src == extra.bytes src)=true) :
    let out := emission src layout d placed extent extra orig
    encodePathStorage src s layout d physical=.ok out ∧
      ∀ i : Fin extra.len, Reader.readU8 out (extra.pos+i)=Reader.readU8 src (orig.pos+i) := by
  dsimp only
  constructor
  · unfold encodePathStorage
    simp only [source,selected,enters,Bool.false_eq_true,↓reduceIte,elected,bind,Except.bind]
    change (if dynamicStorageEnd placed.encodedSize (endsAt src s d old.addr objects) == placed.encodedSize
      then _ else _) = _
    rw [maximum,if_neg (by simpa using grows)]
    have room : (decide (extent≤old.file.len) && orig.within src.size && extra.within (encodedFileSize layout))=true := by
      simp [bounds.1,bounds.2.1,bounds.2.2]
    have openArea : (![⟨0,Layout.ehdrSize⟩,⟨layout.header.phoff.val,layout.phdrs.size*Layout.phdrSize⟩,
        ⟨layout.header.shoff.val,layout.sections.size*Layout.shdrSize⟩].any extra.overlaps && clear extra layout.sections)=true := by
      simp only [fixed,Bool.not_false,safe,Bool.and_self]
    subst orig extra extent endAt
    dsimp only [endsAt,bind,pure] at room move openArea
    unfold clear at openArea
    simp only [pure,Except.pure]
    have yes (b : Bool) (text : String) (ok : b=true) : need b text=.ok () := by simp [need,ok];rfl
    erw [yes _ "declared dynamic backing is outside the original or planned file" room]
    erw [yes _ "declared dynamic backing overlaps planned structure" openArea]
    erw [yes _ "moved dynamic storage would replace other source bytes" move]
    rfl
  · unfold emission
    apply backing
    · rw [oldArea]
    · exact bounds.2.1
    · simpa [headerWrites] using bounds.2.2
    · exact safe

end DynamicStorage
