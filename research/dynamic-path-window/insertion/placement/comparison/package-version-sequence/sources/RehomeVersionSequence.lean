import RehomePackageRead
import RemovalVersionBudget
import RehomeSequence
namespace ElfDenotation.PackageVersions
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat TypedGapInsertion
open UsefulConstruction GapInsertion VersionWindowReplay RelocationNames RuntimeSymbolBindings DirectBoundary
open NameOnly.RuntimeCore NamedSectionTable SharedDocument
local instance : QueryPolicy := aarch64Names

def dataMeaning (data : Data) :=
  (pairMeaning PackageNeed.meaning data.1,pairMeaning PackageDefinition.meaning data.2)

theorem removal_target
    (run : RolePlacementOperations.remove mid = .ok result)
    (plan : CommonRemoval.Plan mid)
    (seen : SymbolRunpathChoice.observe mid = .ok ((x::xs,other),declared)) :
    ∃ p : CommonRemoval.Plan mid, result.val.target = (CommonRemoval.realize p).target := by
  obtain ⟨p,hp⟩ := CommonRemoval.qualify_of_plan plan
  have common : CommonRemoval.remove mid = .ok (CommonRemoval.realize p) := by
    simp [CommonRemoval.remove,hp]
  have stable := StableRemoval.changed common seen
  unfold RolePlacementOperations.remove at run
  cases q : qualifyRemove mid with
  | error e => simp [q,Bind.bind,Except.bind] at run
  | ok ev =>
    simp only [q,SharedLoadGeometry.attach_ok _ stable,Bind.bind,Except.bind,Pure.pure,Except.pure,Except.ok.injEq] at run
    cases run
    exact ⟨p,rfl⟩

theorem sequence_versions
    (h : sourcePlacement? true src before .runpath text rx rw relro dyn ri wi li di sym got ss ps = true)
    (u : UsefulInsertion (sourcePlacement_iff.mp h) watch)
    (geom : RehomeRemoval.Geometry (sourcePlacement_iff.mp h))
    (symbols : RehomeReferences.SymbolClear before (versionLocations (sourcePlacement_iff.mp h)).1
      (versionLocations (sourcePlacement_iff.mp h)).2 (requestedDynamicSize before .runpath text-16) = true)
    (data : Data) (read : captureAt src (ofBoundary before) = .ok data)
    (need : available (sourcePlacement_iff.mp h) .need = true)
    (defs : available (sourcePlacement_iff.mp h) .definition = true)
    (budget : safe (ofBoundary before) (movedData (poolWindow (versionLocations (sourcePlacement_iff.mp h)).2) data)
      [((versionLocations (sourcePlacement_iff.mp h)).1.offset,requestedDynamicSize before .runpath text-16)] = true)
    (result : Sequence src text) :
    observe src = .ok (dataMeaning data) ∧ observe result.middle = .ok (dataMeaning data) ∧
      observe result.output = .ok (dataMeaning data) := by
  rcases result with ⟨mid,final,produced,removed,eff,_,_,_⟩
  dsimp only
  obtain ⟨out,run,rfl⟩ := produced
  obtain ⟨b,cap,hdr,writes⟩ := public_placed h u read need defs geom run
  obtain ⟨out',run',⟨plan⟩⟩ := ThreePolicyRemoval.rehome_plan h u geom symbols
  cases Except.ok.inj (run.symm.trans run')
  obtain ⟨done,rm,rfl⟩ := removed
  obtain ⟨_,_,_,present⟩ := eff
  obtain ⟨q,target⟩ := removal_target rm plan present
  have checked : safe (ofBoundary b) (movedData (poolWindow (versionLocations (sourcePlacement_iff.mp h)).2) data) q.writes = true := by
    apply safe_inside _ (writes q)
    unfold safe shtRange at budget ⊢
    simpa only [ofBoundary,hdr] using budget
  have old := boundary_input before
  have middle := boundary_input b
  have final := removal_read q middle cap checked
  refine ⟨by simp [observe,old,read,dataMeaning,Bind.bind,Except.bind,Pure.pure,Except.pure],?_,?_⟩
  · simp [observe,middle,cap,dataMeaning,movedData,moved_meaning,Bind.bind,Except.bind,Pure.pure,Except.pure]
  · rw [target]
    simpa only [movedData,moved_meaning,dataMeaning] using final
end ElfDenotation.PackageVersions
