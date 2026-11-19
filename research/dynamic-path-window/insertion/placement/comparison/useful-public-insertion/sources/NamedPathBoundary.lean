import NamedBoundaryGeometry
import NamedHashCapture
import StructuralReadback
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument DirectBoundary
open NameOnly.RuntimeCore UsefulConstruction GapInsertion VersionWindowReplay NamedSectionTable DirectSpecification

theorem construct_boundary
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (doc : DocumentResources c) (syms : SymbolResources c) (hash : HashResources c)
    (defs : ∀ old, defFamily source before.image = .ok old → VersionSourceProfile c OwnerCatalogue.definition old) :
    ∃ w, scheduleWithReuse true source before mode path = .ok w ∧
      constructWithReuse true source before mode path = .ok (w.emit source) ∧
    ∃ b : Boundary (w.emit source), readBoundary (w.emit source) = .ok b ∧
      b.image.order = before.image.order ∧ b.image.header = before.image.header ∧
      GapProgramAction.rows rx rw relro ri wi li di (requestedPoolSize before mode path)
        (requestedDynamicSize before mode path) (sourceBacking true source before mode path rw relro wi li)
        before.image.programs = .ok b.image.programs ∧
      b.image.layout.program.offset.val = (versionLocations c).1.offset ∧
      b.image.layout.program.address.val = (versionLocations c).1.address ∧
      b.image.sections = NamedSectionTable.payload before (versionLocations c).1 (versionLocations c).2 ∧
      b.image.dynamic.pool = ⟨(versionLocations c).2.address,(versionLocations c).2.offset,(versionLocations c).2.size⟩ ∧
      b.image.dynamic.entries.map entryMeaning = pathMeaning (some (mode,path)) (entriesMeaning before.image) ∧
      b.image.versions = before.image.versions ∧ b.definitions = before.definitions ∧
      b.definitionSection = before.definitionSection ∧ b.hash = before.hash ∧ b.symbolCells = before.symbolCells := by
  obtain ⟨w,scheduled,built,prep,hp,comp,hc,image,read,order,header,shape,sections,rows,entries,pool,
    meaning,versions,grows⟩ := construct_document c doc
  have sr : image.sections.rows = ownedRows before (versionLocations c).1 (versionLocations c).2 := by rw [sections]; rfl
  have sn : image.sections.names = before.image.sections.names := by rw [sections]; rfl
  obtain ⟨_,_,de,_,_,defRead,_,runtime,defSections⟩ := named_definitions c scheduled doc.separate doc.fileWord defs
    image order shape prep.property comp.toRenderedDynamic rows sr sn pool
  obtain ⟨hcapture,hashRead,hashEq,cellsEq⟩ := named_hash c syms hash doc.separate doc.fileWord w scheduled image
    order shape prep.property comp.toRenderedDynamic rows sections pool
  let b : Boundary (w.emit source) := ⟨image,hcapture,hashRead,de,defRead,read⟩
  obtain ⟨action,off,addr⟩ := boundary_geometry c doc w scheduled b order header
  exact ⟨w,scheduled,built,b,b.readback,order,header,action,off,addr,sections,pool,meaning,versions,runtime,defSections,hashEq,cellsEq⟩
end ElfDenotation.TypedGapInsertion
