import NativeHeaderFrame
import DecodedFrame
import ProjectedSpellingPool
import OldSource
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
namespace OriginalComparison.ModeImage
set_option maxHeartbeats 500000
attribute [local irreducible] decodeSectionContent NeededReplacement.poolCells
def pcell (h : ElfHeader) (i : Nat) : Span := ⟨h.phoff.val + i*Layout.phdrSize,56⟩
def scell (h : ElfHeader) (i : Nat) : Span := ⟨h.shoff.val + i*Layout.shdrSize,64⟩
def field (s : SectionHeader) : Span := ⟨s.offset.val,s.size.val⟩
abbrev rows (src : ByteArray) (h : ElfHeader) := Decode.decodeShdrs src h.shoff.val h.shnum.toNat

structure Frames (src : ByteArray) (ws : Words) (h : ElfHeader) : Prop where
  header : Licensed src ws [⟨0,64⟩]
  programs : ∀ k : Fin h.phnum.toNat, Licensed src ws [pcell h k]
  table : ∀ k : Fin h.shnum.toNat, Licensed src ws [scell h k]
theorem Frames.tables (f : Frames src ws h) :
    Parse.parseHeader (emit src ws) = Parse.parseHeader src ∧
    Decode.decodePhdrs (emit src ws) h.phoff.val h.phnum.toNat =
      Decode.decodePhdrs src h.phoff.val h.phnum.toNat ∧
    rows (emit src ws) h = rows src h := by
  have hb := emit_read f.header (s:=Span.mk 0 64) (by simp)
  refine ⟨Parse.header_frame emit_size hb,?_,?_⟩
  · apply Array.ext
    · simp
    · intro k hk _
      have fit : k < h.phnum.toNat := by simpa using hk
      have lic := f.programs ⟨k,fit⟩
      have bound := (lic.2 (pcell h k) (by simp)).1
      have bytes := emit_read lic (s:=pcell h k) (by simp)
      rw [Decode.decodePhdrs_getElem,Decode.decodePhdrs_getElem,
        decodePhdr_eq_slice _ _ (by simpa [pcell] using bound),decodePhdr_eq_slice src (h.phoff.val+k*56) (by exact bound)]
      exact congrArg (fun b => Decode.decodePhdr b 0) bytes
  · apply Array.ext
    · simp [rows]
    · intro k hk _
      have fit : k < h.shnum.toNat := by simpa [rows] using hk
      have lic := f.table ⟨k,fit⟩
      have bound := (lic.2 (scell h k) (by simp)).1
      have bytes := emit_read lic (s:=scell h k) (by simp)
      simp only [rows,Decode.decodeShdrs_getElem]
      rw [decodeShdr_eq_slice _ _ (by simpa [scell] using bound),decodeShdr_eq_slice src (h.shoff.val+k*64) (by exact bound)]
      exact congrArg (fun b => Decode.decodeShdr b 0) bytes


def patchSection (src : ByteArray) (ws : Words) (h : SectionHeader) : Elf.Section :=
  let original := sectionFromShdr src h
  if h.type == Layout.ShType.SHT_NOBITS || !ws.any (fun w => (field h).overlaps w.1) then original
  else
    let payload := NeededReplacement.poolCells src ws (field h)
    {original with content := decodeSectionContent payload {h with offset := ⟨0⟩}}

def model (src : ByteArray) (ws : Words) (hd : ElfHeader) : ElfFile :=
  ⟨hd,Decode.decodePhdrs src hd.phoff.val hd.phnum.toNat,(rows src hd).map (patchSection src ws)⟩

def Resource (src : ByteArray) (ws : Words) (hd : ElfHeader) : Prop :=
  (∀ sh ∈ rows src hd, sh.type ≠ Layout.ShType.SHT_NOBITS →
    if ws.any (fun w => (field sh).overlaps w.1) then (field sh).pos+(field sh).len ≤ src.size
    else Licensed src ws [field sh])

theorem section_image (valid : Licensed src ws []) (h : SectionHeader) (cover : h.type ≠ Layout.ShType.SHT_NOBITS →
    if ws.any (fun w => (field h).overlaps w.1) then (field h).pos+(field h).len ≤ src.size else Licensed src ws [field h]) :
    sectionFromShdr (emit src ws) h = patchSection src ws h := by
  by_cases nb : h.type = Layout.ShType.SHT_NOBITS
  · simp only [patchSection,nb,beq_self_eq_true,Bool.true_or,ite_true]
    unfold sectionFromShdr
    congr 1
    exact Research.ProductionInsertion.decodeSectionContent_frame _ _ _ _ rfl rfl (by simp [nb])
  · cases hit : ws.any (fun w => (field h).overlaps w.1) with
    | false =>
      have lic : Licensed src ws [field h] := by simpa [hit] using cover nb
      simp only [patchSection,beq_eq_false_iff_ne.mpr nb,hit,Bool.not_false,Bool.false_or,ite_true]
      unfold sectionFromShdr
      congr 1
      exact Research.ProductionInsertion.decodeSectionContent_frame (emit src ws) src h h rfl rfl (fun _ => emit_read lic (s:=field h) (by simp))
    | true =>
      have fits : (field h).pos+(field h).len ≤ src.size := by simpa [hit] using cover nb
      have emitted := NeededReplacement.poolCells_emitted valid fits
      have sz : (NeededReplacement.poolCells src ws (field h)).size = h.size.val := by
        unfold NeededReplacement.poolCells; change (Array.ofFn _).size = _; exact Array.size_ofFn
      simp only [patchSection,beq_eq_false_iff_ne.mpr nb,hit,Bool.not_true,Bool.false_or,Bool.false_eq_true,ite_false]
      unfold sectionFromShdr
      congr 1
      apply Research.ProductionInsertion.decodeSectionContent_frame _ _ h {h with offset := ⟨0⟩} rfl rfl
      intro _
      simp only [Reader.readBytes,Nat.zero_add]
      have whole : (NeededReplacement.poolCells src ws (field h)).extract 0 h.size.val = NeededReplacement.poolCells src ws (field h) := by rw [←sz,ByteArray.extract_zero_size]
      exact emitted.trans whole.symm

theorem image (valid : Licensed src ws []) (geom : Frames src ws hd) (res : Resource src ws hd)
    (header : Parse.parseHeader src = .ok hd) : parseImage (emit src ws) = .ok (model src ws hd) := by
  obtain ⟨hh,ph,sh⟩ := geom.tables
  unfold parseImage
  rw [hh,header]
  change Except.ok (ε:=ParseError) (ElfFile.mk hd _ (sectionsFromShdrs (emit src ws) (rows (emit src ws) hd))) = _
  rw [sh,ph]
  unfold model sectionsFromShdrs
  congr 2
  apply Array.map_congr_left
  intro x hx
  exact section_image valid x (res x hx)

end OriginalComparison.ModeImage
#print axioms OriginalComparison.ModeImage.image
