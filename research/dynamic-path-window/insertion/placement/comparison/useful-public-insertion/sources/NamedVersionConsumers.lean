import NamedVersionResources
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore ScheduleAudit ScheduleMaterialization SharedDefinitionProbe UsefulConstruction GapInsertion
open OwnerCatalogue VersionWindowReplay NamedSectionTable GapLoadGeometry

abbrev versionLocations
    (_c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps) : Location × Location :=
  let b := sourceBacking true source before mode path rw relro wi li
  (⟨rw.offset.val-b,rw.address.val-b,requestedDynamicSize before mode path,0⟩,
   ⟨rx.offset.val+rx.fileSize.val,rx.address.val+rx.fileSize.val,requestedPoolSize before mode path,0⟩)

theorem named_version_selection
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (built : scheduleWithReuse true source before mode path = .ok writes)
    (sep : UsefulSuccess.noSectionOverlap before.image = true) (word : source.size ≤ 2^64)
    (rule : Rule) (versionRule : rule = need ∨ rule = definition)
    (observed : selectFamily rule source before.image.programs before.image.dynamic.rows before.image.sections.rows
      before.image.sections.names before.image.dynamic.pool.address before.image.dynamic.pool.offset
      before.image.dynamic.pool.size = .ok old)
    (profile : VersionSourceProfile c rule old)
    (shape : List.Forall₂ (LoadShape rw rx wi ri (sourceBacking true source before mode path rw relro wi li)
      (requestedPoolSize before mode path)) before.image.programs.zipIdx actual)
    (facts : PreparedPathMeaning before desired edited)
    (component : RenderedDynamic edited.pool edited.dynamicPlans (pathReferenceValue allocation before)) :
    let (d,p) := versionLocations c
    ∃ fresh, selectFamily rule (writes.emit source) actual (component.entries.map Entry.row) (ownedRows before d p)
      before.image.sections.names p.address p.offset p.size = .ok fresh ∧ FamilyGrows old fresh := by
  exact select_versions_of_rendered before writes sep (association_resources c writes built word)
    facts component rule versionRule observed
    (profile.mapping c shape (by simp [ProgramSchedule.emit,eagerBuffer_eq]))

theorem named_need
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (built : scheduleWithReuse true source before mode path = .ok writes)
    (sep : UsefulSuccess.noSectionOverlap before.image = true) (word : source.size ≤ 2^64)
    (profile : VersionSourceProfile c need before.image.versionSelection)
    (shape : List.Forall₂ (LoadShape rw rx wi ri (sourceBacking true source before mode path rw relro wi li)
      (requestedPoolSize before mode path)) before.image.programs.zipIdx actual)
    (facts : PreparedPathMeaning before desired edited)
    (component : RenderedDynamic edited.pool edited.dynamicPlans (pathReferenceValue allocation before)) :
    let (d,p) := versionLocations c
    ∃ fresh, selectFamily need (writes.emit source) actual (component.entries.map Entry.row) (ownedRows before d p)
      before.image.sections.names p.address p.offset p.size = .ok fresh ∧
      FamilyGrows before.image.versionSelection fresh ∧
      (match fresh with
      | none => Except.ok []
      | some f => Versions.decodeBoth (writes.emit source) before.image.order ⟨p.offset,p.size⟩
          f.runtime ⟨p.offset,p.size⟩ f.sectionArea f.count) = .ok before.image.versions := by
  obtain ⟨fresh,select,relation⟩ := named_version_selection c built sep word need (Or.inl rfl)
    (source_need_selection before) profile shape facts component
  exact ⟨fresh,select,relation,need_read before _ _ fresh relation (by simp [ProgramSchedule.emit,eagerBuffer_eq])
    (version_texts c built) (profile.frames built)⟩

theorem named_definitions
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (built : scheduleWithReuse true source before mode path = .ok writes)
    (sep : UsefulSuccess.noSectionOverlap before.image = true) (word : source.size ≤ 2^64)
    (profile : ∀ old, defFamily source before.image = .ok old → VersionSourceProfile c definition old)
    (image : Image) (order : image.order = before.image.order)
    (shape : List.Forall₂ (LoadShape rw rx wi ri (sourceBacking true source before mode path rw relro wi li)
      (requestedPoolSize before mode path)) before.image.programs.zipIdx image.programs)
    (facts : PreparedPathMeaning before desired edited)
    (component : RenderedDynamic edited.pool edited.dynamicPlans (pathReferenceValue allocation before))
    (rows : image.dynamic.rows = component.entries.map Entry.row)
    (sects : image.sections.rows = ownedRows before (versionLocations c).1 (versionLocations c).2)
    (names : image.sections.names = before.image.sections.names)
    (pool : image.dynamic.pool = ⟨(versionLocations c).2.address,(versionLocations c).2.offset,(versionLocations c).2.size⟩) :
    ∃ old fresh captured, defFamily source before.image = .ok old ∧ FamilyGrows old fresh ∧
      SelectedVersionDefinitions.capture (writes.emit source) image = .ok captured ∧
      captured.selection = fresh.map defView ∧ captured.runtime = before.definitionCapture.runtime ∧
      captured.sectionRows = before.definitionCapture.sectionRows := by
  obtain ⟨old,oldRead,oldView⟩ := source_def_family before
  have resources := profile old oldRead
  obtain ⟨fresh,selected,relation⟩ := named_version_selection c built sep word definition (Or.inr rfl)
    oldRead resources shape facts component
  have targetRead : defFamily (writes.emit source) image = .ok fresh := by
    simp only [defFamily,rows,sects,names,pool]; exact selected
  have text : Texts source (writes.emit source) (poolOf before.image) (poolOf image) := by
    simp only [poolOf,pool]; exact version_texts c built
  obtain ⟨captured,read,chosen,r,s⟩ := definition_capture before _ image old fresh oldView targetRead relation order
    (by simp [ProgramSchedule.emit,eagerBuffer_eq]) text (resources.frames built)
  exact ⟨old,fresh,captured,oldRead,relation,read,chosen,r,s⟩
end ElfDenotation.TypedGapInsertion
