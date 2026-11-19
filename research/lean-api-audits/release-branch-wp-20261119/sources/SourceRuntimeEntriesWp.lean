import TypedRuntimeEntriesWp
import FullTableSourceGeometry
import StructuralReadback
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open DirectSpecification NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization SharedDefinitionProbe UsefulConstruction GapInsertion

/-- Source placement/resources and numeric interval separation suffice for the
actual emitted byte reader to discover the requested ordered dynamic meaning. -/
theorem construct_runtime_meaning
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (geometry : FullTableSourceGeometry.geometry? true source before mode path rx rw relro
      ri wi li di sym got ss ps = true)
    (poolNoWrap : rx.address.val+rx.fileSize.val+requestedPoolSize before mode path ≤ 2^64) :
    ∃ target old, runtimeEntries source = .ok old ∧
      TypedGapInsertion.constructWithReuse true source before mode path = .ok target ∧
      (DirectBoundary.readBoundary source >>= fun parsed =>
        TypedGapInsertion.constructWithReuse true source parsed mode path) = .ok target ∧
      runtimeEntries target = .ok (pathMeaning (some (mode,path)) old) := by
  obtain ⟨writes,scheduled,afterHeader,separate⟩ := FullTableSourceGeometry.numeric_schedule c geometry
  have clear : tableClear before writes = true := by
    simp only [tableClear,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    exact ⟨afterHeader,separate⟩
  have built : TypedGapInsertion.constructWithReuse true source before mode path = .ok (writes.emit source) := by
    simp only [TypedGapInsertion.constructWithReuse,scheduled,Functor.map,Except.map]
  refine ⟨writes.emit source,_,runtimeEntries_source before,built,?_,?_⟩
  · simp only [before.readback,Bind.bind,Except.bind,built]
  · exact entries_of_schedule c writes scheduled clear poolNoWrap
end ElfDenotation.TypedGapInsertion
