import NamedDocumentImage
import SourceProgramReadback
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore UsefulConstruction GapInsertion NamedSectionTable

/-- Recover the physical program action and the actual selected DYNAMIC coordinates
    from the same captured output. Layout selection retains multiplicity. -/
theorem boundary_geometry
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (res : DocumentResources c) (w : ProgramSchedule source.size)
    (scheduled : scheduleWithReuse true source before mode path = .ok w)
    (b : DirectBoundary.Boundary (w.emit source))
    (order : b.image.order = before.image.order) (header : b.image.header = before.image.header) :
    GapProgramAction.rows rx rw relro ri wi li di (requestedPoolSize before mode path)
      (requestedDynamicSize before mode path) (sourceBacking true source before mode path rw relro wi li)
      before.image.programs = .ok b.image.programs ∧
    b.image.layout.program.offset.val = (versionLocations c).1.offset ∧
    b.image.layout.program.address.val = (versionLocations c).1.address := by
  obtain ⟨s,hs,_,_,_,_,_,programs,_,_,action,_,read,_⟩ :=
    construct_read_prefix c res.geometry res.poolNoWrap res.opaqueMapping
  cases Except.ok.inj (hs.symm.trans scheduled)
  have captured := b.programsRead
  rw [order,header] at captured
  cases Except.ok.inj (read.symm.trans captured)
  obtain ⟨chosen,select,off,addr,_,_⟩ := (GapProgramAction.action_geometry c action res.poolNoWrap).2.2
  have eq : b.image.layout.program = chosen := by simpa using b.image.layout.programSelected.symm.trans select
  exact ⟨action,eq ▸ off,eq ▸ addr⟩
end ElfDenotation.TypedGapInsertion
