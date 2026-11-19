import JoinedInsertionContext
import StaticWindowSites
import ExecutableContextWindows
namespace ElfDenotation.TypedGapInsertion.ContextReads
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedDocument
open NameOnly.RuntimeCore SectionVersions GapInsertion UsefulConstruction NamedSectionTable

/-- Decoder-output equations used internally in composition with readBoundary, entirely
apart from the source-side admission requirements. -/
structure DecodedRoles (after : DirectBoundary.Boundary target) (before : DirectBoundary.Boundary src)
    (programs : List Program) (placed : List Section) (bind poolIndex : Nat) (d p : Location) : Prop where
  order : after.image.order = before.image.order
  header : after.image.header = before.image.header
  programsEq : after.image.programs = programs
  rows : after.image.sections.rows = placed
  names : after.image.sections.names = before.image.sections.names
  binding : after.image.layout.binding.index = bind
  poolLink : field after.image.layout.sectionRow .link = poolIndex
  rootValue : after.image.layout.program.address.val = d.address
  rootSection : field after.image.layout.sectionRow .address = d.address
  poolAd : after.image.dynamic.pool.address = p.address
  poolOff : after.image.dynamic.pool.offset = p.offset
  poolLen : after.image.dynamic.pool.size = p.size

/-- Source-side window, symbol, page and placement conditions imply success of the
*existing* complete context interpreter when the decoder supplies its image equations. -/
theorem observe_of_source {bind poolIndex : Nat}
    (c : PlacementConditions true src before mode path rx rw relro dyn ri wi li di sym got ss poolSym)
    (w : ProgramSchedule src.size) (programs : List Program)
    (action : GapProgramAction.rows rx rw relro ri wi li di (requestedPoolSize before mode path)
      (requestedDynamicSize before mode path) (sourceBacking true src before mode path rw relro wi li)
      before.image.programs = .ok programs)
    (oldRead : InsertionContext.observe src before watch = .ok old)
    (oldWatch : before.image.sections.rows.filter (watchRow watch) = [wr])
    (oldCode : (before.image.sections.rows.filter codeRow).all
      (codeRow? src ⟨[],[]⟩ before.image.programs) = true)
    (tableRes : TableResources before w bind poolIndex d p)
    (x : StaticSites.StaticFacts)
    (statics : StaticSites.Inputs src before w (placedRows before.image.sections.rows bind poolIndex d p)
      bind poolIndex d p root poolWord x)
    (windows : WindowProfile src w programs before.image.order root before.image.sections.rows
      (placedRows before.image.sections.rows bind poolIndex d p) before.image.sections.names watch wr gr name got)
    (poolNoWrap : rx.address.val+rx.fileSize.val+requestedPoolSize before mode path ≤ 2^64)
    (budget : sourceBacking true src before mode path rw relro wi li ≤ rw.address.val % 4096)
    (pageResources : ∀ page ∈ [4096,16384,65536],
      PageWindowResources.planned before.image.header src.size page
        (GlibcPHTObserver.scan page before.image.header.phoff.val before.image.header.phnum.val before.image.programs)
        rw rx wi ri (sourceBacking true src before mode path rw relro wi li) (requestedPoolSize before mode path)
        before.image.programs = true)
    (after : DirectBoundary.Boundary (w.emit src))
    (dec : DecodedRoles after before programs (placedRows before.image.sections.rows bind poolIndex d p)
      bind poolIndex d p) :
    InsertionContext.observe (w.emit src) after watch = .ok old := by
  obtain ⟨table,_,rows,names⟩ := read_table before w tableRes
  have out : WindowResults src (w.emit src) before root watch wr gr name got programs table := by
    refine ⟨rows ▸ windows.watchSelected,windows.watchLive,readWatch _ _ _ _ _ windows.watchOK,?_,
      windows.gotOff,readGot _ _ _ _ _ _ _ windows.gotOK,?_⟩
    · rw [rows,names]; exact windows.gotSelected
    · intro im prog sections
      apply readCode src w im programs _ prog _ windows.codeOK
      rw [sections,rows]; exact windows.codeSelected
  obtain ⟨sym',ss',pSym',sites,pool⟩ := StaticSites.window_sites src before w x statics after table out
    rows names dec.order dec.rows dec.names dec.binding dec.poolLink dec.rootValue dec.rootSection
    dec.poolAd dec.poolOff dec.poolLen
  have prot := action_protection c action oldRead poolNoWrap budget
  apply observe_join out oldRead oldWatch oldCode dec.programsEq (dec.rows.trans rows.symm)
    (dec.names.trans names.symm) sites pool prot
  intro current selected
  have sourceR := c.relroSelected
  have oldR : before.image.programs.filter (fun p => p.kind.val == 0x6474e552) = [relro] := by
    rw [← List.zipIdx_map_fst 0 before.image.programs, List.filter_map]
    exact congrArg (List.map Prod.fst) sourceR
  apply PageWindowResources.contextPages_retained oldRead oldR
    (by rw [dec.programsEq]; exact selected) (dec.programsEq ▸ prot)
  intro page member
  exact PageWindowResources.action_target_pageView c action poolNoWrap (pageResources page member)
    (w.emit src) after.image (by rw [dec.header]; exact .refl _) dec.programsEq
    (by simp [ProgramSchedule.emit,ScheduleMaterialization.eagerBuffer_eq])
end ElfDenotation.TypedGapInsertion.ContextReads
