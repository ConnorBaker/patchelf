import NamedOwnedBindings
import NamedSectionLayout
namespace ElfDenotation.NamedSectionTable
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore NameOnly.RuntimeCore
open SectionVersions SharedDocument ScheduleAudit ScheduleMaterialization TypedGapInsertion UsefulConstruction

/-- The real owned-section decoder returns the two moved rows, retains all foreign
rows and their names, and reselects the same numeric bindings. -/
theorem decode_owned (before : DirectBoundary.Boundary source) (s : ProgramSchedule source.size)
    (separated : UsefulSuccess.noSectionOverlap before.image = true)
    (table : TableResources before s (dynamicIndex before) (poolIndex before) d p)
    (association : AssociationResources source s d p) :
    SharedSectionFormat.decodeOwnedWith sectionOwners (s.emit source) before.image.order
      before.image.header p.address p.offset p.size = .ok (payload before d p) := by
  obtain ⟨t,observed,rows,names⟩ := read_table before s table
  have bindings := owned before s separated association
  unfold SharedSectionFormat.decodeOwnedWith
  rw [observed]
  simp only [Bind.bind,Except.bind,rows,names]
  rw [bindings]
  rfl
end ElfDenotation.NamedSectionTable
