import TypedRuntimeEntries
import FullTableSourceGeometry
import NamedOpaqueRanges
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore DirectSpecification UsefulConstruction GapInsertion

theorem construct_read_prefix
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (geometry : FullTableSourceGeometry.geometry? true source before mode path rx rw relro ri wi li di sym got ss ps = true)
    (poolNoWrap : rx.address.val+rx.fileSize.val+requestedPoolSize before mode path ≤ 2^64)
    (resources : opaqueMappings before rw rx wi ri (sourceBacking true source before mode path rw relro wi li)
      (requestedPoolSize before mode path)) :
    ∃ writes, scheduleWithReuse true source before mode path = .ok writes ∧
      TypedGapInsertion.constructWithReuse true source before mode path = .ok (writes.emit source) ∧
    ∃ prep, preparePath before (some (mode,path)) = .ok prep ∧
    ∃ comp, terminatedPathDynamic (sourceAllocation true source before mode path rx rw relro dyn wi li prep.val)
        before prep.val = .ok comp ∧
    ∃ programs payload ranges,
      GapProgramAction.rows rx rw relro ri wi li di (requestedPoolSize before mode path) (requestedDynamicSize before mode path)
        (sourceBacking true source before mode path rw relro wi li) before.image.programs = .ok programs ∧
      runtimeHeader (writes.emit source) = .ok (before.image.order,before.image.header) ∧
      readPrograms (writes.emit source) before.image.order before.image.header = .ok programs ∧
      List.Forall₂ (GapLoadGeometry.LoadShape rw rx wi ri (sourceBacking true source before mode path rw relro wi li)
        (requestedPoolSize before mode path)) before.image.programs.zipIdx programs ∧
      SharedDynamicFormat.decode dynamicOwners (writes.emit source) before.image.order programs = .ok payload ∧
      payload.rows = comp.entries.map Entry.row ∧
      payload.pool = ⟨rx.address.val+rx.fileSize.val,rx.offset.val+rx.fileSize.val,prep.val.pool.bytes.size⟩ ∧
      payload.entries = comp.entries ∧ payload.entries.map entryMeaning = pathMeaning (some (mode,path)) (entriesMeaning before.image) ∧
      opaqueRanges (writes.emit source) programs payload.rows = .ok ranges := by
  obtain ⟨writes,scheduled,afterHeader,separate⟩ := FullTableSourceGeometry.numeric_schedule c geometry
  have clear : tableClear before writes = true := by
    simp only [tableClear,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    exact ⟨afterHeader,separate⟩
  obtain ⟨prep,hp,comp,hc,programs,payload,action,header,prog,shape,read,rows,pool,entries,meaning⟩ :=
    payload_of_schedule c writes scheduled clear poolNoWrap
  obtain ⟨ranges,rangeRead⟩ := emitted_opaque_ranges c prep.property comp.toRenderedDynamic shape
    (target := writes.emit source) (by simp [ProgramSchedule.emit,ScheduleMaterialization.eagerBuffer_eq]) resources
  exact ⟨writes,scheduled,by simp only [constructWithReuse,scheduled,Functor.map,Except.map],prep,hp,comp,hc,programs,payload,ranges,action,header,
    prog,shape,read,rows,pool,entries,meaning,rows ▸ rangeRead⟩
end ElfDenotation.TypedGapInsertion
