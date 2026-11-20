import ModelOwnership
import NativeHeaderFrame
import DecodedFrame
import FilledWindow
open Patchelf.Elf Patchelf.Elf.Encoder
namespace FixedOrigin
/-- All bounds refer to the proposed numeric model, before encoding. -/
def Window (t : ElfFile) (p n a k : Nat) : Prop := a+k ≤ encodedFileSize t ∧ Separate p n a k
instance : Decidable (Window t p n a k) := by unfold Window; infer_instance
def FillGeometry (t : ElfFile) (p n : Nat) : Prop :=
  Window t p n 0 64 ∧
  (∀ i : Fin t.header.phnum.toNat, Window t p n (t.header.phoff.val+i.val*56) 56) ∧
  (∀ i : Fin t.header.shnum.toNat, Window t p n (t.header.shoff.val+i.val*64) 64) ∧
  ∀ i : Fin t.sections.size, let s := t.sections[i]
    s.type ≠ Layout.ShType.SHT_NOBITS → Window t p n s.offset.val s.shdrSize
instance : Decidable (FillGeometry t p n) := by unfold FillGeometry; infer_instance

attribute [local irreducible] Decode.decodePhdrs Decode.decodeShdrs decodeSectionContent

private theorem programFrame (x y : ByteArray) (h : ElfHeader)
    (w : ∀ i : Fin h.phnum.toNat, let a:=h.phoff.val+i.val*56
      a+56 ≤ x.size ∧ a+56 ≤ y.size ∧ x.extract a (a+56) = y.extract a (a+56)) :
    Decode.decodePhdrs x h.phoff.val h.phnum.toNat = Decode.decodePhdrs y h.phoff.val h.phnum.toNat := by
  apply Array.ext (by simp)
  intro i hi _
  obtain ⟨hx,hy,eq⟩ := w ⟨i,by simpa using hi⟩
  rw [Decode.decodePhdrs_getElem,Decode.decodePhdrs_getElem,decodePhdr_eq_slice _ _ hx,decodePhdr_eq_slice y _ hy]
  exact congrArg (fun z => Decode.decodePhdr z 0) eq

private theorem sectionFrame (x y : ByteArray) (h : ElfHeader)
    (w : ∀ i : Fin h.shnum.toNat, let a:=h.shoff.val+i.val*64
      a+64 ≤ x.size ∧ a+64 ≤ y.size ∧ x.extract a (a+64) = y.extract a (a+64)) :
    Decode.decodeShdrs x h.shoff.val h.shnum.toNat = Decode.decodeShdrs y h.shoff.val h.shnum.toNat := by
  apply Array.ext (by simp)
  intro i hi _
  obtain ⟨hx,hy,eq⟩ := w ⟨i,by simpa using hi⟩
  rw [Decode.decodeShdrs_getElem,Decode.decodeShdrs_getElem,decodeShdr_eq_slice _ _ hx,decodeShdr_eq_slice y _ hy]
  exact congrArg (fun z => Decode.decodeShdr z 0) eq

private theorem sectionsFrame (x y : ByteArray) (ss : Array Section)
    (same : ∀ i : Fin ss.size, let s:=ss[i]; s.type ≠ Layout.ShType.SHT_NOBITS →
      x.extract s.offset.val (s.offset.val+s.shdrSize) = y.extract s.offset.val (s.offset.val+s.shdrSize)) :
    sectionsFromShdrs x (ss.map toShdr) = sectionsFromShdrs y (ss.map toShdr) := by
  unfold sectionsFromShdrs
  apply Array.map_congr_left
  intro r hr
  obtain ⟨s,hs,rfl⟩ := Array.mem_map.mp hr
  obtain ⟨i,hi,rfl⟩ := Array.getElem_of_mem hs
  unfold sectionFromShdr
  congr 1
  apply Patchelf.Research.ProductionInsertion.decodeSectionContent_frame _ _ _ _ rfl rfl
  exact same ⟨i,hi⟩

private theorem parseImage_frame (x y : ByteArray) (h : ElfHeader) (ss : Array Section)
    (hx : Parse.parseHeader x = .ok h) (hy : Parse.parseHeader y = .ok h)
    (ph : Decode.decodePhdrs x h.phoff.val h.phnum.toNat = Decode.decodePhdrs y h.phoff.val h.phnum.toNat)
    (sh : Decode.decodeShdrs x h.shoff.val h.shnum.toNat = Decode.decodeShdrs y h.shoff.val h.shnum.toNat)
    (rows : Decode.decodeShdrs y h.shoff.val h.shnum.toNat = ss.map toShdr)
    (secs : sectionsFromShdrs x (ss.map toShdr) = sectionsFromShdrs y (ss.map toShdr)) :
    parseImage x = parseImage y := by
  unfold parseImage
  rw [hx,hy]
  change Except.ok (ε:=ParseError) (ElfFile.mk h _ (sectionsFromShdrs x _)) =
    Except.ok (ElfFile.mk h _ (sectionsFromShdrs y _))
  rw [ph,sh,rows,secs]

theorem parse_after_fill (src : ByteArray) (t : ElfFile) (p n : Nat) (valid : t.IsValid)
    (pre : EncodePreconditions t) (old : p+n ≤ src.size) (room : p+n ≤ encodedFileSize t)
    (geom : FillGeometry t p n) :
    parse (src.copySlice p (encodeBody t) p n) = .ok ⟨t,valid⟩ := by
  let b := encodeBody t
  let out := src.copySlice p b p n
  have extent : b.size = encodedFileSize t := encodeBody_size_eq t
  have inside : p+n ≤ b.size := extent.symm ▸ room
  have outSize : out.size = b.size := fill_size old inside
  have both {a k : Nat} (w : Window t p n a k) : a+k ≤ out.size ∧ a+k ≤ b.size ∧
      out.extract a (a+k) = b.extract a (a+k) := by
    have fit : a+k ≤ b.size := by rw [extent]; exact w.1
    exact ⟨outSize.symm ▸ fit,fit,fill_window old inside fit w.2⟩
  have canonical : encode t = b := by
    simp only [b,encode_eq,pre.syncOk,prepLayoutForEncode_of_layoutAlreadyValid pre.layoutOk]
  have rd := decodeRoundtripWitness_of_preconditions t valid pre
  have hdr : Parse.parseHeader b = .ok t.header := by rw [←canonical]; exact rd.parseHeader_ok
  have rows : Decode.decodeShdrs b t.header.shoff.val t.header.shnum.toNat = t.sections.map toShdr := by
    rw [←canonical]; exact rd.shdrs_decode
  have image : parseImage out = parseImage b := parseImage_frame out b t.header t.sections
    ((Parse.header_frame outSize (both geom.1).2.2).trans hdr) hdr
    (programFrame _ _ _ (fun i => both (geom.2.1 i))) (sectionFrame _ _ _ (fun i => both (geom.2.2.1 i)))
    rows (sectionsFrame _ _ _ (fun i live => (both (geom.2.2.2 i live)).2.2))
  have eq : parse out = parse b := by unfold parse; rw [image]
  exact eq.trans (reopenOwnership valid pre).1
end FixedOrigin
#print axioms FixedOrigin.parse_after_fill
