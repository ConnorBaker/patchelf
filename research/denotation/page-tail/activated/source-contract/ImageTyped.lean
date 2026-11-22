import CleanTyped
import Image
open Patchelf Elf ClassView StoredNeeded CleanTyped
namespace ImageTyped
theorem interpreted (r : Moved.Image src) (h : ElfHeader)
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
  apply Array.map_congr_left
  intro s _
  change sectionFromShdr r.clean s = {sectionFromShdr {} s with content := (decodeSectionContent (if s.type=Layout.ShType.SHT_NOBITS then ByteArray.empty else (SourceReads.actual r.clean).window ⟨s.offset.val,s.size.val⟩) {s with offset:=⟨0⟩})}
  unfold sectionFromShdr
  congr 1
  apply Research.ProductionInsertion.decodeSectionContent_frame _ _ s {s with offset:=⟨0⟩} rfl rfl
  intro kind
  simp only [kind,if_false,Reader.readBytes,SourceReads.actual,Span.bytes,Nat.zero_add]
  simp [ByteArray.extract_extract]
end ImageTyped
