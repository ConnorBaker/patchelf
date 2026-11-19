import NamedPayloadSchedule
import ActualSchedule

namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization SharedDefinitionProbe UsefulConstruction GapInsertion

/-- Source placement resources produce the actual ordered schedule; its typed PHT
is the encoding of the selected row action. The suffix comes from this same call. -/
theorem schedule_success
    (c : PlacementConditions reuse source before mode path rx rw relro dyn ri wi li di sym got ss ps) :
    ∃ writes programs, scheduleWithReuse reuse source before mode path = .ok writes ∧
      GapProgramAction.rows rx rw relro ri wi li di (requestedPoolSize before mode path)
        (requestedDynamicSize before mode path) (sourceBacking reuse source before mode path rw relro wi li)
        before.image.programs = .ok programs ∧
      rowDemands source.size before.image.order (program .elf64) before.image.header.phoff.val
        (programs.map (programValuesEquiv .elf64).symm) = .ok writes.pht := by
  obtain ⟨_,_,_,_,writes,programs,_,_,_,built,action,phtEq,_,_,_⟩ := payload_schedule c
  exact ⟨writes,programs,built,action,phtEq⟩

theorem construct_success
    (c : PlacementConditions reuse source before mode path rx rw relro dyn ri wi li di sym got ss ps) :
    ∃ target, TypedGapInsertion.constructWithReuse reuse source before mode path = .ok target := by
  obtain ⟨writes,_,built,_,_⟩ := schedule_success c
  exact ⟨writes.emit source,emit_of_schedule before built⟩

end ElfDenotation.TypedGapInsertion
