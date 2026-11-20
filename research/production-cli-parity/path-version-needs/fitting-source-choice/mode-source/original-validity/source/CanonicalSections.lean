import TagCellRead
open Patchelf Patchelf.Elf ClassView StoredNeeded
namespace OriginalComparison.ModeImage
open OriginalComparison.ModeValidity

theorem dynamic_section (valid : Licensed src ws [])
    (kind : sh.type = Layout.ShType.SHT_DYNAMIC)
    (cover : sh.type ≠ Layout.ShType.SHT_NOBITS →
      if ws.any (fun w => (field sh).overlaps w.1) then (field sh).pos+(field sh).len ≤ src.size
      else Licensed src ws [field sh])
    (cells : ∀ i, i < sh.size.val/16 → EntryResource src ws (sh.offset.val+i*16) force) :
    patchSection src ws sh = {sectionFromShdr src sh with content := SectionContent.dynamic ((Decode.decodeDynamic src sh.offset.val (sh.size.val/16)).map (retag force))} := by
  rw [←section_image valid sh cover]
  have mapped := dynamic_map (retag force) (retag_null force) src (emit src ws)
    sh.offset.val sh.offset.val (sh.size.val/16) (fun i hi => entry_retag valid (cells i hi))
  unfold sectionFromShdr
  simp only [decodeSectionContent,kind]
  simp only [show Layout.ShType.SHT_DYNAMIC ≠ Layout.ShType.SHT_NOBITS by decide,
    show Layout.ShType.SHT_DYNAMIC ≠ Layout.ShType.SHT_STRTAB by decide,
    dite_false,dite_true,Layout.dynEntrySize]
  rw [mapped]

theorem kept_section (valid : Licensed src ws [])
    (lic : Licensed src ws [field sh]) :
    patchSection src ws sh = sectionFromShdr src sh := by
  rw [←section_image valid sh (fun _ => by split <;> first | exact (lic.2 _ (by simp)).1 | exact lic)]
  unfold sectionFromShdr
  congr 1
  exact Research.ProductionInsertion.decodeSectionContent_frame _ _ _ _ rfl rfl
    (fun _ => emit_read lic (s:=field sh) (by simp))

theorem pool_section (valid : Licensed src ws [])
    (kind : sh.type = Layout.ShType.SHT_STRTAB)
    (cover : sh.type ≠ Layout.ShType.SHT_NOBITS →
      if ws.any (fun w => (field sh).overlaps w.1) then (field sh).pos+(field sh).len ≤ src.size
      else Licensed src ws [field sh])
    (pool : (field sh).bytes (emit src ws) = fresh.bytes) :
    patchSection src ws sh = {sectionFromShdr src sh with content := .strtab fresh} := by
  rw [←section_image valid sh cover]
  unfold sectionFromShdr
  simp only [decodeSectionContent,kind]
  simp only [show Layout.ShType.SHT_STRTAB ≠ Layout.ShType.SHT_NOBITS by decide,dite_false,dite_true]
  cases fresh
  simp only [Decode.decodeStringTable]
  congr 2
  exact congrArg StringTable.mk pool
end OriginalComparison.ModeImage
