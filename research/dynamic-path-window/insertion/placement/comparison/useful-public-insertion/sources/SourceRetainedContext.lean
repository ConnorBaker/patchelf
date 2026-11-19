import ContextOfPlacement
import NamedDocumentImage
namespace ElfDenotation.TypedGapInsertion.ContextReads
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedDocument
open NameOnly.RuntimeCore SectionVersions GapInsertion UsefulConstruction NamedSectionTable

abbrev sourceSchedule (_c : PlacementConditions true src before mode path rx rw relro dyn ri wi li di sym got ss ps) :=
  (scheduleWithReuse true src before mode path).toOption.getD ⟨[],[]⟩

abbrev sourcePrograms (_c : PlacementConditions true src before mode path rx rw relro dyn ri wi li di sym got ss ps) :=
  (GapProgramAction.rows rx rw relro ri wi li di (requestedPoolSize before mode path)
    (requestedDynamicSize before mode path) (sourceBacking true src before mode path rw relro wi li)
    before.image.programs).toOption.getD []

/-- Source selectors, requested allocation arithmetic, and the finite byte supports
of each retained observer. PlacementConditions proves both totalized plans succeed. -/
structure ContextSourceResources
    (c : PlacementConditions true src before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (watch : InsertionContext.Watch) : Prop where
  oldCode : (before.image.sections.rows.filter codeRow).all
    (codeRow? src ⟨[],[]⟩ before.image.programs) = true
  support : ∃ wr x, before.image.sections.rows.filter (watchRow watch) = [wr] ∧
    StaticSites.Inputs src before (sourceSchedule c) (ownedRows before (versionLocations c).1 (versionLocations c).2)
      (dynamicIndex before) (poolIndex before) (versionLocations c).1 (versionLocations c).2
      (UInt64.ofNat (versionLocations c).1.address) (UInt64.ofNat (versionLocations c).2.address) x ∧
    WindowProfile src (sourceSchedule c) (sourcePrograms c) before.image.order
      (UInt64.ofNat (versionLocations c).1.address) before.image.sections.rows
      (ownedRows before (versionLocations c).1 (versionLocations c).2) before.image.sections.names watch wr x.got x.gotName got
  budget : sourceBacking true src before mode path rw relro wi li ≤ rw.address.val % 4096
  pages : ∀ page ∈ [4096,16384,65536], PageWindowResources.planned before.image.header src.size page
    (GlibcPHTObserver.scan page before.image.header.phoff.val before.image.header.phnum.val before.image.programs)
    rw rx wi ri (sourceBacking true src before mode path rw relro wi li) (requestedPoolSize before mode path)
    before.image.programs = true

/-- Decode of the document determines its role selection at the existing public boundary. -/
theorem decodedRoles_of_document
    (c : PlacementConditions true src before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (action : GapProgramAction.rows rx rw relro ri wi li di (requestedPoolSize before mode path)
      (requestedDynamicSize before mode path) (sourceBacking true src before mode path rw relro wi li)
      before.image.programs = .ok programs)
    (noWrap : rx.address.val+rx.fileSize.val+requestedPoolSize before mode path ≤ 2^64)
    (after : DirectBoundary.Boundary target) (orderEq : after.image.order = before.image.order)
    (hdr : after.image.header = before.image.header) (prog : after.image.programs = programs)
    (sec : after.image.sections = payload before (versionLocations c).1 (versionLocations c).2)
    (pool : after.image.dynamic.pool = ⟨(versionLocations c).2.address,(versionLocations c).2.offset,(versionLocations c).2.size⟩) :
    DecodedRoles after before programs (ownedRows before (versionLocations c).1 (versionLocations c).2)
      (dynamicIndex before) (poolIndex before) (versionLocations c).1 (versionLocations c).2 := by
  have selected := after.image.layout.bindingSelected
  rw [congrArg SharedSectionFormat.Payload.bindings sec] at selected
  have bindEq := (List.cons.inj (before.image.layout.bindingSelected.symm.trans selected)).1
  have found := after.image.layout.sectionSelected
  rw [congrArg SharedSectionFormat.Payload.rows sec,←bindEq] at found
  have rowEq := Option.some.inj ((selected_row before).symm.trans found)
  obtain ⟨d,single,_,addr,_,_⟩ := (GapProgramAction.action_geometry c action noWrap).2.2
  have dynSel := after.image.layout.programSelected
  rw (occs := .pos [1]) [prog] at dynSel
  have eq := (List.cons.inj (single.symm.trans dynSel)).1
  have addrEq : after.image.layout.program.address.val = (versionLocations c).1.address := eq ▸ addr
  refine ⟨orderEq,hdr,prog,sec ▸ rfl,sec ▸ rfl,bindEq ▸ rfl,rowEq ▸ rfl,addrEq,?_,pool ▸ rfl,pool ▸ rfl,pool ▸ rfl⟩
  rw [←rowEq]
  change _ % (256^8) = _
  exact Nat.mod_eq_of_lt (addrEq ▸ after.image.layout.program.address.isLt)

/-- The public caller provides its already-derived target document equations.
All program/section selectors and retained reads follow from the finite source resources. -/
theorem observe_source
    (c : PlacementConditions true src before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (doc : DocumentResources c) (resources : ContextSourceResources c watch)
    (w : ProgramSchedule src.size) (built : scheduleWithReuse true src before mode path = .ok w)
    (oldRead : InsertionContext.observe src before watch = .ok old)
    (after : DirectBoundary.Boundary (w.emit src)) (orderEq : after.image.order = before.image.order)
    (hdr : after.image.header = before.image.header) (prog : after.image.programs = sourcePrograms c)
    (sec : after.image.sections = payload before (versionLocations c).1 (versionLocations c).2)
    (pool : after.image.dynamic.pool = ⟨(versionLocations c).2.address,(versionLocations c).2.offset,(versionLocations c).2.size⟩) :
    InsertionContext.observe (w.emit src) after watch = .ok old := by
  obtain ⟨_,programs,_,act,_⟩ := schedule_success c
  have planned : sourcePrograms c = programs := by simp [sourcePrograms,act,Except.toOption]
  have actual : sourceSchedule c = w := by simp [sourceSchedule,built,Except.toOption]
  obtain ⟨wr,x,oldWatch,support,windows⟩ := resources.support
  rw [actual] at support windows
  have table := (section_placement_of_source c w built doc.fileWord doc.separate doc.table).table
  have dec := decodedRoles_of_document c act doc.poolNoWrap after orderEq hdr (prog.trans planned) sec pool
  exact observe_of_source c w programs act oldRead oldWatch resources.oldCode table x support
    (planned ▸ windows) doc.poolNoWrap resources.budget resources.pages after dec
end ElfDenotation.TypedGapInsertion.ContextReads
