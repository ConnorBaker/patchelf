import CleanInput
import NativeHeaderFrame
import DecodedFrame

open Patchelf Elf ClassView StoredNeeded
namespace CleanTyped
attribute [local irreducible] decodeSectionContent Decode.decodeShdr Decode.decodePhdr Parse.parseHeader

private def table (b : SourceReads.File) (base stride n : Nat) (read : ByteArray → Nat → α) : Array α :=
  Array.ofFn (n := n) fun i => read (b.window ⟨base+i.val*stride,stride⟩) 0

def rows (b : SourceReads.File) (h : ElfHeader) :=
  table b h.shoff.val 64 h.shnum.toNat Decode.decodeShdr

private def readSection (b : SourceReads.File) (sh : SectionHeader) : Elf.Section :=
  let payload := if sh.type = Layout.ShType.SHT_NOBITS then ByteArray.empty
    else b.window ⟨sh.offset.val,sh.size.val⟩
  {sectionFromShdr {} sh with content := decodeSectionContent payload {sh with offset := ⟨0⟩}}

def image (b : SourceReads.File) (h : ElfHeader) : ElfFile :=
  ⟨h,table b h.phoff.val 56 h.phnum.toNat Decode.decodePhdr,(rows b h).map (readSection b)⟩

private theorem section_eq (bs : ByteArray) (s : SectionHeader) :
    sectionFromShdr bs s = readSection (SourceReads.actual bs) s := by
  unfold sectionFromShdr readSection
  congr 1
  apply Research.ProductionInsertion.decodeSectionContent_frame bs _ s {s with offset := ⟨0⟩} rfl rfl
  intro kind
  simp only [kind,if_false,Reader.readBytes,SourceReads.actual,Span.bytes,Nat.zero_add]
  simp [ByteArray.extract_extract]

structure Fits (size : Nat) (h : ElfHeader) : Prop where
  program : h.phoff.val+h.phnum.toNat*56 ≤ size
  readSection : h.shoff.val+h.shnum.toNat*64 ≤ size
instance : Decidable (Fits size h) := decidable_of_iff _ ⟨fun p : _ ∧ _ => ⟨p.1,p.2⟩, fun p => ⟨p.program,p.readSection⟩⟩

theorem tables (bs : ByteArray) (h : ElfHeader) (fit : Fits bs.size h) :
    Decode.decodePhdrs bs h.phoff.val h.phnum.toNat = table (SourceReads.actual bs) h.phoff.val 56 h.phnum.toNat Decode.decodePhdr ∧
    Decode.decodeShdrs bs h.shoff.val h.shnum.toNat = rows (SourceReads.actual bs) h := by
  constructor
  · apply Array.ext
    · simp [table]
    · intro i hi _
      have bound : i<h.phnum.toNat := by simpa only [Decode.decodePhdrs_size] using hi
      simp only [Decode.decodePhdrs_getElem,table,Array.getElem_ofFn,SourceReads.actual,Span.bytes]
      exact decodePhdr_eq_slice _ _ (by have := fit.program; omega)
  · apply Array.ext
    · simp [rows,table]
    · intro i hi _
      have bound : i<h.shnum.toNat := by simpa only [Decode.decodeShdrs_size] using hi
      simp only [Decode.decodeShdrs_getElem,rows,table,Array.getElem_ofFn,SourceReads.actual,Span.bytes]
      exact decodeShdr_eq_slice _ _ (by have := fit.readSection; omega)

theorem interpreted (r : Moved.Result src raw) (h : ElfHeader)
    (head : Parse.parseHeader src = .ok h) (fits : Fits src.size h)
    (keep : r.file.window ⟨0,64⟩ = src.extract 0 64) :
    parseImage r.clean = .ok (image r.file h) ∧
      Decode.decodeShdrs r.clean h.shoff.val h.shnum.toNat = rows r.file h := by
  have size : r.clean.size=src.size := by rw [r.clean_eq,emit_size]
  rw [r.fileActual] at keep ⊢
  obtain ⟨program,sh⟩ := tables r.clean h (size ▸ fits)
  have head' := (Parse.header_frame size keep).trans head
  refine ⟨?_,sh⟩
  unfold parseImage
  rw [head']
  change Except.ok (ε:=ParseError) (ElfFile.mk h _ _) = _
  simp only [image,program,sh,sectionsFromShdrs]
  apply congrArg (fun ss => Except.ok (ε:=ParseError) (ElfFile.mk h _ ss))
  exact Array.map_congr_left (fun s _ => section_eq r.clean s)
end CleanTyped
