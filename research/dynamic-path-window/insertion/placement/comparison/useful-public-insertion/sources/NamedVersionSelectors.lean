import NamedFamilySelection
import PathDynamicLaws
namespace ElfDenotation.NamedSectionTable
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore NameOnly.RuntimeCore
open SectionVersions SharedDocument ScheduleAudit ScheduleMaterialization TypedGapInsertion UsefulConstruction
open OwnerCatalogue

/-- Both actual version selectors on the inserted path's rendered DYNAMIC. The source
address/count observations follow from the retained dynamic entries and registry. -/
theorem select_versions_of_rendered
    (before : DirectBoundary.Boundary source) (s : ProgramSchedule source.size)
    (sep : UsefulSuccess.noSectionOverlap before.image = true) (res : AssociationResources source s d p)
    (facts : PreparedPathMeaning before desired edited)
    (component : RenderedDynamic edited.pool edited.dynamicPlans (pathReferenceValue allocation before))
    (rule : Rule) (family : rule = need ∨ rule = definition)
    (old : selectFamily rule source oldPs before.image.dynamic.rows before.image.sections.rows before.image.sections.names
      before.image.dynamic.pool.address before.image.dynamic.pool.offset before.image.dynamic.pool.size = .ok selection)
    (mapping : ∀ f, selection = some f → runtimeWindow source oldPs f.address = .ok f.runtime →
      FamilyWindowRealized rule source oldPs (some f) → ∃ area,
        runtimeWindow (s.emit source) newPs f.address = .ok area ∧ area.offset = f.runtime.offset ∧
        f.runtime.size ≤ area.size ∧ FamilyWindowRealized rule (s.emit source) newPs (some {f with runtime := area})) :
    ∃ result, selectFamily rule (s.emit source) newPs (component.entries.map Entry.row) (ownedRows before d p)
      before.image.sections.names p.address p.offset p.size = .ok result ∧ FamilyGrows selection result := by
  apply selectFamily_transport before s sep res rule _ _ _ _ old mapping
  · rcases family with rfl | rfl <;> decide
  · rcases family with rfl | rfl <;> decide
  · apply PathDynamicLaws.rendered_retained_selector facts component <;> rcases family with rfl | rfl <;> decide
  · apply PathDynamicLaws.rendered_retained_selector facts component <;> rcases family with rfl | rfl <;> decide

end ElfDenotation.NamedSectionTable
