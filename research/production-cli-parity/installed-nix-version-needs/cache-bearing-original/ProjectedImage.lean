import ModeImage
import PhysicalOwners
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
namespace Patchelf.Elf.ResolutionCache.Phases
open Projection OriginalComparison.ModeImage

def programImage (src : ByteArray) (ws : Words) (h : ElfHeader) :=
  Array.ofFn fun i : Fin h.phnum.toNat => Decode.decodePhdr (window src ws (pcell h i)) 0

def sectionImage (src : ByteArray) (ws : Words) (h : ElfHeader) :=
  Array.ofFn fun i : Fin h.shnum.toNat => Decode.decodeShdr (window src ws (scell h i)) 0

theorem programs (valid : Licensed src ws []) (h : ElfHeader)
    (fit : h.phoff.val+h.phnum.toNat*56 ≤ src.size) :
    Decode.decodePhdrs (emit src ws) h.phoff.val h.phnum.toNat = programImage src ws h := by
  apply Array.ext
  · simp [programImage]
  · intro i hi _
    have small : i<h.phnum.toNat := by simpa using hi
    rw [Decode.decodePhdrs_getElem,decodePhdr_eq_slice _ _ (by simp only [emit_size]; omega)]
    simp only [programImage,Array.getElem_ofFn]
    exact congrArg (fun b => Decode.decodePhdr b 0) (window_eq valid (pcell h i))

theorem sections (valid : Licensed src ws []) (h : ElfHeader)
    (fit : h.shoff.val+h.shnum.toNat*64 ≤ src.size) :
    Decode.decodeShdrs (emit src ws) h.shoff.val h.shnum.toNat = sectionImage src ws h := by
  apply Array.ext
  · simp [sectionImage]
  · intro i hi _
    have small : i<h.shnum.toNat := by simpa using hi
    rw [Decode.decodeShdrs_getElem,decodeShdr_eq_slice _ _ (by simp only [emit_size]; omega)]
    simp only [sectionImage,Array.getElem_ofFn]
    exact congrArg (fun b => Decode.decodeShdr b 0) (window_eq valid (scell h i))

def typedModel (src : ByteArray) (ws : Words) (h : ElfHeader) : ElfFile :=
  ⟨h,programImage src ws h,(sectionImage src ws h).map (patchSection src ws)⟩

theorem parse_image {src : ByteArray} {ws : Words} {h : ElfHeader} (valid : Licensed src ws [])
    (header : Parse.parseHeader (emit src ws) = .ok h)
    (p : h.phoff.val+h.phnum.toNat*56 ≤ src.size) (s : h.shoff.val+h.shnum.toNat*64 ≤ src.size)
    (frames : ∀ sh ∈ sectionImage src ws h, sh.type ≠ Layout.ShType.SHT_NOBITS →
      if ws.any (fun w => (OriginalComparison.ModeImage.field sh).overlaps w.1)
      then sh.offset.val+sh.size.val ≤ src.size else Licensed src ws [OriginalComparison.ModeImage.field sh]) :
    parseImage (emit src ws) = .ok (typedModel src ws h) := by
  unfold parseImage
  rw [header]
  change Except.ok (ε:=ParseError) (ElfFile.mk h _ _) = _
  rw [programs valid h p]
  unfold sectionsFromShdrs
  rw [sections valid h s]
  unfold typedModel
  congr 2
  apply Array.map_congr_left
  intro x hx
  exact section_image valid x (frames x hx)

end Patchelf.Elf.ResolutionCache.Phases
