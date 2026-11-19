import NamedSymbolCells
import NamedHashReads
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore UsefulConstruction GapInsertion VersionWindowReplay NamedSectionTable

theorem named_hash
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (syms : SymbolResources c) (hash : HashResources c) (sep : UsefulSuccess.noSectionOverlap before.image = true)
    (word : source.size ≤ 2^64) (w : ProgramSchedule source.size)
    (scheduled : scheduleWithReuse true source before mode path = .ok w)
    (image : Image) (order : image.order = before.image.order)
    (shape : List.Forall₂ (GapLoadGeometry.LoadShape rw rx wi ri (sourceBacking true source before mode path rw relro wi li)
      (requestedPoolSize before mode path)) before.image.programs.zipIdx image.programs)
    (facts : PreparedPathMeaning before desired edited)
    (comp : RenderedDynamic edited.pool edited.dynamicPlans (pathReferenceValue allocation before))
    (rows : image.dynamic.rows = comp.entries.map Entry.row)
    (sections : image.sections = NamedSectionTable.payload before (versionLocations c).1 (versionLocations c).2)
    (pool : image.dynamic.pool = ⟨(versionLocations c).2.address,(versionLocations c).2.offset,(versionLocations c).2.size⟩) :
    ∃ captured, SelectedHash.capture (w.emit source) image = .ok captured ∧
      captured.observation = before.hash ∧ captured.cells = before.symbolCells := by
  obtain ⟨table,selected,_,_,off,count⟩ := named_symbol_select c syms sep word w scheduled image shape facts comp rows sections pool
  have cells := named_symbol_cells c syms w scheduled image order pool
  rw [←off,←count] at cells
  obtain ⟨sysv,gnu⟩ := named_hash_reads c hash w scheduled image order shape facts comp rows
  have n : before.hash.symbols.length = before.symbolCells.length := by rw [before.hashSymbols,List.length_map]
  rw [n] at sysv gnu
  obtain ⟨captured,read,observation,_,cellEq⟩ := hash_capture_of_reads (named_pool_start c w scheduled image pool)
    selected cells sysv gnu
  refine ⟨captured,read,observation.trans ?_,cellEq⟩
  rw [order,←before.hashCapture.order_eq,←before.hashSymbols]
  rfl
end ElfDenotation.TypedGapInsertion
