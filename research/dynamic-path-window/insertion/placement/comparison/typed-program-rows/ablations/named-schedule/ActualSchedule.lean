import TypedGapInsertion
namespace ElfDenotation.TypedGapInsertion
open Growth NameOnly.RuntimeCore LocalRoles RoleCore
/-- The public writer materializes the schedule that the observer can also query. -/
theorem actual_schedule (before : DirectBoundary.Boundary source) :
    constructWithReuse reuse source before mode path =
      ProgramSchedule.emit source <$> scheduleWithReuse reuse source before mode path := rfl

theorem emit_of_schedule (before : DirectBoundary.Boundary source)
    (built : scheduleWithReuse reuse source before mode path = .ok writes) :
    constructWithReuse reuse source before mode path = .ok (writes.emit source) := by
  rw [actual_schedule,built]; rfl
end ElfDenotation.TypedGapInsertion
