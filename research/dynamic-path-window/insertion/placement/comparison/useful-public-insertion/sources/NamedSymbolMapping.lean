import NamedSymbolResources
import SourceSymbolElection
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore UsefulConstruction GapInsertion VersionWindowReplay SectionVersions
/-- Exact offset and reserved record follow from the source selection, LOAD occurrence
    and source write support for the symbol table. -/
theorem symbol_mapping
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (res : SymbolResources c) (w : ProgramSchedule source.size)
    (scheduled : scheduleWithReuse true source before mode path = .ok w)
    (shape : List.Forall₂ (GapLoadGeometry.LoadShape rw rx wi ri (sourceBacking true source before mode path rw relro wi li)
      (requestedPoolSize before mode path)) before.image.programs.zipIdx programs)
    (pointer : selector before.image.dynamic.rows 6 = .ok (some address))
    (sourceExtent : Extent source before.image.programs)
    (old : mapExtent source before.image.programs address width = .ok sourceExtent)
    (fileOffset : before.symbols.offset = sourceExtent.offset)
    (count : before.symbols.count = width / 24) (divides : width % 24 = 0) :
    ∃ extent, mapExtent (w.emit source) programs address width = .ok extent ∧
      extent.offset = before.symbols.offset ∧ ∀ i : Fin 24, (w.emit source).byte (extent.offset+i.val) = 0 := by
  have widthEq : before.symbols.count*24 = width := by omega
  have own := res.owners address pointer
  rw [widthEq] at own
  obtain ⟨pos,size⟩ := mapExtent_fields old
  have noWrap : address+width ≤ 2^64 := by simpa only [pos,size] using sourceExtent.noWrap
  have fits : before.symbols.offset+width ≤ source.size := by simpa only [←fileOffset,size] using sourceExtent.fits
  obtain ⟨extent,read,off⟩ := map_source_span c shape
    (target := w.emit source) (by simp [ProgramSchedule.emit,ScheduleMaterialization.eagerBuffer_eq]) own noWrap fits
  refine ⟨extent,read,off,?_⟩
  intro i
  have hi : i.val < before.symbols.count*24 := by have := i.isLt; have := before.symbols.positive; omega
  rw [off,symbol_bytes c res w scheduled ⟨i.val,hi⟩,before.symbols.reservedZero i]
end ElfDenotation.TypedGapInsertion
