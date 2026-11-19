import NamedSourceSections
import NamedImageAssembly
import NamedVersionConsumers
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore UsefulConstruction GapInsertion NamedSectionTable DirectSpecification OwnerCatalogue VersionWindowReplay

/-- Source resources for this physical realization of the requested ordered path operation. -/
structure DocumentResources
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps) : Prop where
  geometry : FullTableSourceGeometry.geometry? true source before mode path rx rw relro ri wi li di sym got ss ps = true
  poolNoWrap : rx.address.val + rx.fileSize.val + requestedPoolSize before mode path ≤ 2^64
  opaqueMapping : opaqueMappings before rw rx wi ri (sourceBacking true source before mode path rw relro wi li)
    (requestedPoolSize before mode path)
  fileWord : source.size ≤ 2^64
  separate : UsefulSuccess.noSectionOverlap before.image = true
  table : admits before ((sourceFields true source before mode path rx rw relro ri wi li di sym got ss ps).drop 17)
    (dynamicIndex before) (poolIndex before) (versionLocations c).1 (versionLocations c).2 = true
  need : VersionSourceProfile c OwnerCatalogue.need before.image.versionSelection

theorem construct_document
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (res : DocumentResources c) :
    ∃ writes, scheduleWithReuse true source before mode path = .ok writes ∧
      constructWithReuse true source before mode path = .ok (writes.emit source) ∧
    ∃ prep, preparePath before (some (mode,path)) = .ok prep ∧
    ∃ comp, terminatedPathDynamic (sourceAllocation true source before mode path rx rw relro dyn wi li prep.val)
      before prep.val = .ok comp ∧
    ∃ image, SharedDocument.decode (writes.emit source) = .ok image ∧ image.order = before.image.order ∧
      image.header = before.image.header ∧
      List.Forall₂ (GapLoadGeometry.LoadShape rw rx wi ri (sourceBacking true source before mode path rw relro wi li)
        (requestedPoolSize before mode path)) before.image.programs.zipIdx image.programs ∧
      image.sections = NamedSectionTable.payload before (versionLocations c).1 (versionLocations c).2 ∧
      image.dynamic.rows = comp.entries.map Entry.row ∧ image.dynamic.entries = comp.entries ∧
      image.dynamic.pool = ⟨(versionLocations c).2.address,(versionLocations c).2.offset,(versionLocations c).2.size⟩ ∧
      image.dynamic.entries.map entryMeaning = pathMeaning (some (mode,path)) (entriesMeaning before.image) ∧
      image.versions = before.image.versions ∧ FamilyGrows before.image.versionSelection image.versionSelection := by
  obtain ⟨w,scheduled,built,prep,hp,comp,hc,ps,payload,ranges,action,header,prog,shape,read,rows,pool,entries,meaning,rangesRead⟩ :=
    construct_read_prefix c res.geometry res.poolNoWrap res.opaqueMapping
  have resS := section_placement_of_source c w scheduled res.fileWord res.separate res.table
  obtain ⟨sectionRead,layout,layoutRead,_,_⟩ := document_sections c res.poolNoWrap w prep comp action rows pool resS
  have poolSize := prep.property.pool_size
  change prep.val.pool.bytes.size = requestedPoolSize before mode path at poolSize
  rw [poolSize] at pool
  obtain ⟨chosen,selected,grows,versions⟩ := named_need c scheduled res.separate res.fileWord res.need shape prep.property comp.toRenderedDynamic
  refine ⟨w,scheduled,built,prep,hp,comp,hc,_,read_image _ _ _ _ _ _ _ layout chosen before.image.versions header prog read rangesRead sectionRead layoutRead ?_ ?_,
    rfl,rfl,shape,rfl,rows,entries,pool,meaning,rfl,grows⟩
  · rw [rows,pool]; exact selected
  · rw [pool]; exact versions
end ElfDenotation.TypedGapInsertion
