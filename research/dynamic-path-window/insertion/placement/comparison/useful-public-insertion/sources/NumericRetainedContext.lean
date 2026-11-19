import ContextWindowGeometry
import StaticRoleInputs
namespace ElfDenotation.TypedGapInsertion.ContextReads
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedDocument
open NameOnly.RuntimeCore SectionVersions GapInsertion UsefulConstruction NamedSectionTable

/-- Source selection, retained intervals and declared updates of symbolic words.
The read-only predicate makes no reference to an emitted buffer or write schedule. -/
structure NumericContextResources
    (c : PlacementConditions true src before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (watch : InsertionContext.Watch) : Prop where
  oldCode : (before.image.sections.rows.filter codeRow).all
    (codeRow? src ⟨[],[]⟩ before.image.programs) = true
  support : ∃ wr x, before.image.sections.rows.filter (watchRow watch) = [wr] ∧
    StaticSites.SourceInputs src before ((sourceFields true src before mode path rx rw relro ri wi li di sym got ss ps).drop 17)
      (ownedRows before (versionLocations c).1 (versionLocations c).2) (dynamicIndex before) (poolIndex before)
      (versionLocations c).1 (versionLocations c).2 (UInt64.ofNat (versionLocations c).1.address)
      (UInt64.ofNat (versionLocations c).2.address) x ∧ WindowGeometry c watch wr x.got x.gotName
  budget : sourceBacking true src before mode path rw relro wi li ≤ rw.address.val % 4096
  pages : ∀ page ∈ [4096,16384,65536], PageWindowResources.planned before.image.header src.size page
    (GlibcPHTObserver.scan page before.image.header.phoff.val before.image.header.phnum.val before.image.programs)
    rw rx wi ri (sourceBacking true src before mode path rw relro wi li) (requestedPoolSize before mode path)
    before.image.programs = true

theorem NumericContextResources.resources
    (c : PlacementConditions true src before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (numeric : NumericContextResources c watch)
    (noWrap : rx.address.val+rx.fileSize.val+requestedPoolSize before mode path ≤ 2^64) :
    ContextSourceResources c watch := by
  obtain ⟨w,programs,built,act,_⟩ := schedule_success c
  have planned : sourcePrograms c = programs := by simp [sourcePrograms,act,Except.toOption]
  have actual : sourceSchedule c = w := by simp [sourceSchedule,built,Except.toOption]
  obtain ⟨wr,x,selector,roles,windows⟩ := numeric.support
  refine ⟨numeric.oldCode,⟨wr,x,selector,?_,?_⟩,numeric.budget,numeric.pages⟩
  · rw [actual]
    exact StaticSites.inputs_of_numeric c built 0 0 roles
  · rw [actual,planned]
    exact windows.profile c act built noWrap

theorem observe_numeric
    (c : PlacementConditions true src before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (doc : DocumentResources c) (resources : NumericContextResources c watch)
    (w : ProgramSchedule src.size) (built : scheduleWithReuse true src before mode path = .ok w)
    (oldRead : InsertionContext.observe src before watch = .ok old)
    (after : DirectBoundary.Boundary (w.emit src)) (orderEq : after.image.order = before.image.order)
    (hdr : after.image.header = before.image.header) (prog : after.image.programs = sourcePrograms c)
    (sec : after.image.sections = payload before (versionLocations c).1 (versionLocations c).2)
    (pool : after.image.dynamic.pool = ⟨(versionLocations c).2.address,(versionLocations c).2.offset,(versionLocations c).2.size⟩) :
    InsertionContext.observe (w.emit src) after watch = .ok old :=
  observe_source c doc (resources.resources c doc.poolNoWrap) w built oldRead after orderEq hdr prog sec pool
end ElfDenotation.TypedGapInsertion.ContextReads
