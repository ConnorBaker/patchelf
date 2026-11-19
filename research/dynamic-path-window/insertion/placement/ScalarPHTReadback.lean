import HeaderFromSource
import ScalarProgramMeaning
namespace ElfDenotation.GapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization SharedDefinitionProbe UsefulConstruction

/-- Source eligibility and finite header compatibility entail construction, actual
header selection, and decoding of every field in the actual selected PHT. -/
theorem construct_programs
    (conditions : PlacementConditions reuse source before mode path rx rw relro dyn ri wi li di sym got ss ps) :
    let fields := sourceFields reuse source before mode path rx rw relro ri wi li di sym got ss ps
    keepsBytes source before.image.order fields 0 64 = true →
    ∃ target, constructWithReuse reuse source before mode path = .ok target ∧ target.size = source.size ∧
      runtimeHeader target = .ok (before.image.order,before.image.header) ∧
      readPrograms target before.image.order before.image.header = .ok
        (scalarProgramRows source before.image.order before.image.header fields) := by
  intro fields kept
  obtain ⟨target,built,sameSize,overlay⟩ := construct_claimed_overlay conditions
  exact ⟨target,built,sameSize,header_from_claimed before sameSize overlay kept,
    scalar_programs_of_claimed before sameSize overlay⟩

end ElfDenotation.GapInsertion
