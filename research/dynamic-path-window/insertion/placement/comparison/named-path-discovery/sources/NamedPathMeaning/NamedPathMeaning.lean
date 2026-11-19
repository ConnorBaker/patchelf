import NamedPlacedEntries
import NamedPayloadSchedule
import RuntimeEntryMeaning
import StructuralReadback
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization UsefulConstruction GapInsertion DirectSpecification

/-- Old meaning is discovered from the input alone. The output read uses
source-resolved locations and fuel, and elects its own STRTAB/STRSZ and strings. -/
theorem construct_placed_meaning
    (c : PlacementConditions reuse source before mode path rx rw relro dyn ri wi li di sym got ss ps) :
    ∃ old target, runtimeEntries source = .ok old ∧
      (DirectBoundary.readBoundary source >>= fun doc => TypedGapInsertion.constructWithReuse reuse source doc mode path) = .ok target ∧
      placedEntries target before.image.order (rw.offset.val-sourceBacking reuse source before mode path rw relro wi li)
        (requestedDynamicSize before mode path / 16) (rx.address.val+rx.fileSize.val) (rx.offset.val+rx.fileSize.val) =
        .ok (pathMeaning (some (mode,path)) old) := by
  obtain ⟨prep,_,comp,_,writes,_,post,rows,pool,scheduled,_,_,suffix,hr,ht,_⟩ := payload_schedule c
  refine ⟨_,writes.emit source,runtimeEntries_source before,?_,?_⟩
  · rw [before.readback]
    exact emit_of_schedule before scheduled
  · exact emitted_placed_entries c prep comp writes post rows pool suffix hr ht
end ElfDenotation.TypedGapInsertion
