import NamedSymbolSelection
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore UsefulConstruction GapInsertion VersionWindowReplay NamedSectionTable

theorem named_symbol_cells
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (res : SymbolResources c) (w : ProgramSchedule source.size)
    (scheduled : scheduleWithReuse true source before mode path = .ok w)
    (image : Image) (order : image.order = before.image.order)
    (pool : image.dynamic.pool = ⟨(versionLocations c).2.address,(versionLocations c).2.offset,(versionLocations c).2.size⟩) :
    SymbolObservation.readCells (w.emit source) image.order image.dynamic.pool.offset image.dynamic.pool.size
      before.symbols.offset before.symbols.count = .ok before.symbolCells := by
  rw [order,pool]
  apply RetainedSymbolCells.readCells_transport before.symbolCellsRead _ (version_texts c scheduled)
  intro i hi bytes sourceRead
  have oldFits : (⟨before.symbols.offset+i*24⟩ : Span 24).Fits source := by
    have h := before.symbols.fits
    change before.symbols.offset+i*24+24 ≤ source.size
    omega
  have targetFits : (⟨before.symbols.offset+i*24⟩ : Span 24).Fits (w.emit source) := by
    simpa only [Span.Fits,ProgramSchedule.emit,ScheduleMaterialization.eagerBuffer_eq] using oldFits
  simp only [GrowRead.readSpan,oldFits,targetFits,↓reduceIte,Except.ok.injEq] at sourceRead ⊢
  rw [←sourceRead]
  funext j
  simpa only [Nat.add_assoc] using symbol_bytes c res w scheduled ⟨i*24+j.val,by have := j.isLt; omega⟩
end ElfDenotation.TypedGapInsertion
