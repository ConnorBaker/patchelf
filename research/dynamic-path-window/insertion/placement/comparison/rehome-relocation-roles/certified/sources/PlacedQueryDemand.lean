import PlacedRelocationName
import QueryObservationTransport
import RelocationPoolCoordinates
namespace ElfDenotation.RelocationNames
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SymbolObservation RuntimeSymbolBindings
open TypedGapInsertion GapInsertion SharedDocument UsefulConstruction NameOnly.RuntimeCore

def symbolsAt (base : Nat) (pool : SharedDynamicFormat.PoolData) : Symbols :=
  ⟨base,pool.address,pool.size,pool.offset⟩

theorem read_symbolsAt (s : Input) (entry : selector s.rows 11 = .ok (some 24))
    (table : selector s.rows 6 = .ok (some address))
    (pool : SharedDynamicFormat.decodePool [SharedDynamicFormat.poolOwner,SharedDynamicFormat.versionOwner]
      src s.programs s.rows = .ok data) : symbols src s = .ok (symbolsAt address data) := by
  obtain ⟨p,z,e,hm,hoff⟩ := SharedDynamicFormat.decodePool_selected pool
  have p' : selector s.rows 5 = .ok (some data.address) := required_selected p
  have z' : selector s.rows 10 = .ok (some data.size) := required_selected z
  simp [symbols,coordinates,entry,table,p',z',hm,hoff,symbolsAt,require,Bind.bind,Except.bind,Pure.pure,Except.pure]

def demandReady
    (c : PlacementConditions true src before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (base ordinal : Nat) : Prop :=
  ∃ e : Extent src before.image.programs, mapExtent src before.image.programs (base+ordinal*24) 24 = .ok e ∧
    mapped (segments (ContextReads.sourcePrograms c)) (base+ordinal*24) 24 = .ok e.offset ∧
    rehomeSpan c e.offset 4 = true ∧
    ∃ cell, readCell src before.image.order before.image.dynamic.pool.offset before.image.dynamic.pool.size e.offset = .ok cell

theorem placed_demand
    (c : PlacementConditions true src before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (built : scheduleWithReuse true src before mode path = .ok w)
    (s : Input) (o : s.order = before.image.order) (programs : s.programs = ContextReads.sourcePrograms c)
    (ready : demandReady c base ordinal) :
    let pool := (versionLocations c).2
    agreesAt src (w.emit src) (ofBoundary before) s (symbolsAt base before.image.dynamic.pool)
      (symbolsAt base ⟨pool.address,pool.offset,pool.size⟩) ordinal := by
  obtain ⟨e,hm,mapping,clear,cell,read⟩ := ready
  have fields := mapExtent_fields hm
  have fit : e.offset+24 ≤ src.size := fields.2 ▸ e.fits
  have noWrap : base+ordinal*24+24 ≤ 2^64 := fields.1 ▸ fields.2 ▸ e.noWrap
  have sz : (w.emit src).size = src.size := by simp [ProgramSchedule.emit,ScheduleMaterialization.eagerBuffer_eq]
  let ne : Extent (w.emit src) s.programs :=
    ⟨base+ordinal*24,e.offset,24,noWrap,programs ▸ mapping,sz ▸ fit⟩
  have freshMap := SharedLoadGeometry.mapExtent_complete ne
  obtain ⟨fresh,freshRead,name⟩ := placed_name c built read fit clear
  refine ⟨⟨ordinal,e.offset,cell⟩,⟨ordinal,e.offset,fresh⟩,?_,?_,?_⟩
  · simp only [readDemand,ofBoundary,symbolsAt,hm,read,Bind.bind,Except.bind,Pure.pure,Except.pure]
  · dsimp only [readDemand,symbolsAt] 
    change (do let ext ← mapExtent (w.emit src) s.programs (base+ordinal*24) 24
               let cell ← readCell (w.emit src) s.order (versionLocations c).2.offset (versionLocations c).2.size ext.offset
               pure (Demand.mk ordinal ext.offset cell)) = _
    rw [show mapExtent (w.emit src) s.programs (base+ordinal*24) 24 = .ok ne from freshMap,o]
    simp only [ne,Bind.bind,Except.bind,freshRead,Pure.pure,Except.pure]
  · exact Prod.ext rfl name.symm
end ElfDenotation.RelocationNames
