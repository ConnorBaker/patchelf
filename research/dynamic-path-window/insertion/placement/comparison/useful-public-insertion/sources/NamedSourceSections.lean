import NamedDocumentSections
import SourceSectionTable
import NamedPoolWindow
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore UsefulConstruction GapInsertion NamedSectionTable

theorem section_placement_of_source
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (w : ProgramSchedule source.size)
    (scheduled : scheduleWithReuse true source before mode path = .ok w)
    (fileWord : source.size ≤ 2^64)
    (separate : UsefulSuccess.noSectionOverlap before.image = true) :
    let d := dynamicPlace rw (sourceBacking true source before mode path rw relro wi li) (requestedDynamicSize before mode path)
    let p := poolPlace rx (requestedPoolSize before mode path)
    admits before ((sourceFields true source before mode path rx rw relro ri wi li di sym got ss ps).drop 17)
      (dynamicIndex before) (poolIndex before) d p = true → SectionPlacement before w d p := by
  intro d p authority
  obtain ⟨other,hother,table⟩ := resources_of_source c (dynamicIndex before) (poolIndex before) authority
  have same := Except.ok.inj (hother.symm.trans scheduled)
  subst other
  exact ⟨separate,table,association_resources c w scheduled fileWord⟩
end ElfDenotation.TypedGapInsertion
