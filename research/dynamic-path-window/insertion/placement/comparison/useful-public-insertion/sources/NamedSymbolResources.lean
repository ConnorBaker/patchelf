import NamedVersionConsumers
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore UsefulConstruction GapInsertion VersionWindowReplay

structure SymbolResources
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps) : Prop where
  clear : ClearFor c ⟨before.symbols.offset,before.symbols.count*24⟩
  owners : ∀ address, selector before.image.dynamic.rows 6 = .ok (some address) →
    sourceOffsets before.image.programs rw rx wi ri (sourceBacking true source before mode path rw relro wi li)
      (requestedPoolSize before mode path) address (before.symbols.count*24) = [before.symbols.offset]

theorem symbol_bytes
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (res : SymbolResources c) (w : ProgramSchedule source.size)
    (scheduled : scheduleWithReuse true source before mode path = .ok w) :
    ∀ i : Fin (before.symbols.count*24), (w.emit source).byte (before.symbols.offset+i.val) =
      source.byte (before.symbols.offset+i.val) := by
  obtain ⟨s,hs,_,bytes⟩ := construct_span_frame c res.clear.fits res.clear.pht res.clear.scalars
    res.clear.dynamic res.clear.pool
  cases Except.ok.inj (hs.symm.trans scheduled)
  exact bytes

theorem named_pool_start
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (w : ProgramSchedule source.size) (scheduled : scheduleWithReuse true source before mode path = .ok w)
    (image : Image)
    (pool : image.dynamic.pool = ⟨(versionLocations c).2.address,(versionLocations c).2.offset,(versionLocations c).2.size⟩) :
    SelectedHash.poolStart (w.emit source) image = .ok () := by
  obtain ⟨t,old,empty⟩ := SelectedHash.poolStart_empty before.hashCapture.poolRead
  have fresh := version_texts c scheduled 0 t old
  unfold SelectedHash.poolStart
  rw [pool]
  rw [fresh]
  simp [empty,require,Bind.bind,Except.bind,Pure.pure,Except.pure]
end ElfDenotation.TypedGapInsertion
