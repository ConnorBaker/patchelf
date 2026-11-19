import NeededPreparation
import FamilySelectionLaws
namespace ElfDenotation.UsefulConstruction
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open LocalRoles.VersionNeed.Reconstruction Std.WP Lean.Order
set_option experimental.vcgen true

/-- The SAME complete decoder checks the declared positive count against actual records. -/
theorem version_decodeBoth_count
    (observed : Versions.decodeBoth source order runtimePool runtimeArea sectionPool sectionArea count = .ok entries) :
    0 < count ∧ entries.length = count := by
  have spec : Triple (Versions.decodeBoth source order runtimePool runtimeArea sectionPool sectionArea count)
      True (fun entries => 0 < count ∧ entries.length = count) (fun _ => True) := by
    vcgen [Versions.decodeBoth,Versions.decodeViews,Versions.decode,require]
    all_goals simp_all
  exact spec.post_of_ok trivial observed

/-- Actual complete decoding always reads at least one Need record. -/
theorem version_decodeBoth_nonempty
    (observed : Versions.decodeBoth source order runtimePool runtimeArea sectionPool sectionArea count = .ok entries) :
    entries ≠ [] := by
  obtain ⟨positive,length⟩ := version_decodeBoth_count observed
  intro empty
  simp only [empty,List.length_nil] at length
  omega

/-- The actual source-family selection call stored by the one source interpretation. -/
theorem source_need_selection (before : DirectBoundary.Boundary source) :
    OwnerCatalogue.selectFamily OwnerCatalogue.need source before.image.programs before.image.dynamic.rows
      before.image.sections.rows before.image.sections.names before.image.dynamic.pool.address
      before.image.dynamic.pool.offset before.image.dynamic.pool.size = .ok before.image.versionSelection := by
  have spec : Triple (SharedDocument.decode source) True (fun image =>
      OwnerCatalogue.selectFamily OwnerCatalogue.need source image.programs image.dynamic.rows image.sections.rows
        image.sections.names image.dynamic.pool.address image.dynamic.pool.offset image.dynamic.pool.size =
        .ok image.versionSelection) (fun _ => True) := by
    vcgen [SharedDocument.decode] <;> assumption
  exact spec.post_of_ok trivial before.imageRead

/-- Source selection's count is grounded in the SAME actual complete Need decoding. -/
theorem source_version_count (before : DirectBoundary.Boundary source)
    (selected : before.image.versionSelection = some chosen) : chosen.count = before.image.versions.length := by
  have captured := source_version_read before
  simp only [VersionRead,selected] at captured
  exact (version_decodeBoth_count captured).2.symm

/-- Actual source-family absence is equivalent to its complete decoded list being empty. -/
theorem source_version_empty (before : DirectBoundary.Boundary source) :
    before.image.versions = [] ↔ before.image.versionSelection = none := by
  have captured := source_version_read before
  cases selected : before.image.versionSelection with
  | none => simpa only [VersionRead,selected,iff_true] using captured
  | some chosen =>
    simp only [VersionRead,selected] at captured
    have nonempty := version_decodeBoth_nonempty captured
    simp [nonempty]

/-- Semantic replacement preserves the number of complete Need records. -/
theorem prepared_version_count (facts : PreparedNeededMeaning before request edited) :
    edited.versions.length = before.image.versions.length := by
  have count := congrArg List.length facts.versions
  simpa only [List.length_map,facts.meaning,VersionNeed.apply_versions,
    JointOperationSpecification.neededMeaning] using count

/-- Computed-plan absence follows the actual source optional-family interpretation. -/
theorem prepared_version_empty (facts : PreparedNeededMeaning before request edited) :
    edited.versions = [] ↔ before.image.versionSelection = none := by
  rw [← List.length_eq_zero_iff,prepared_version_count facts,List.length_eq_zero_iff,source_version_empty before]

end ElfDenotation.UsefulConstruction
