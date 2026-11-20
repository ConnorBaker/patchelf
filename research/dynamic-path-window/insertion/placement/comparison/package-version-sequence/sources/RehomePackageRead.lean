import PlacedVersionElection
import RehomeQualifiedEvidence
import LeadingWriteBudget
namespace ElfDenotation.PackageVersions
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat TypedGapInsertion
open UsefulConstruction GapInsertion VersionWindowReplay RelocationNames RuntimeSymbolBindings DirectBoundary
open NameOnly.RuntimeCore NamedSectionTable SharedDocument

def movedData (p : Versions.Window) (old : Data) : Data :=
  (old.1.map (movedPair p),old.2.map (movedPair p))

theorem moved_meaning (f : α → β) (p : Versions.Window) (r : Option (PairRead α)) :
    pairMeaning f (r.map (movedPair p)) = pairMeaning f r := by cases r <;> rfl

theorem capture_placed
    (c : PlacementConditions true src before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (scheduled : scheduleWithReuse true src before mode path = .ok w)
    (b : Boundary (w.emit src)) (order : b.image.order = before.image.order)
    (data : Data) (read : captureAt src (ofBoundary before) = .ok data)
    (need : available c .need = true) (defs : available c .definition = true)
    (election : ∀ f, fromRows (w.emit src).size (ofBoundary b) b.image.sections.rows f = planned c f) :
    captureAt (w.emit src) (ofBoundary b) = .ok (movedData (poolWindow (versionLocations c).2) data) := by
  have old := boundary_sections before
  have new := boundary_sections b
  unfold captureAt at read ⊢
  change (do readData src (ofBoundary before) (← SectionVersions.readSections src before.image.order before.image.header)) = _ at read
  change (do readData _ (ofBoundary b) (← SectionVersions.readSections _ b.image.order b.image.header)) = _
  simp only [old,new,Bind.bind,Except.bind] at read ⊢
  obtain ⟨a,oa,ca,pa⟩ := available_facts c .need need
  obtain ⟨d,od,cd,pd⟩ := available_facts c .definition defs
  unfold readData at read ⊢
  simp only [oa,od,election,pa,pd,Bind.bind,Except.bind] at read ⊢
  have grows : src.size ≤ (w.emit src).size := by simp [ProgramSchedule.emit,ScheduleMaterialization.eagerBuffer_eq]
  change (do
    let x ← readPair PackageNeed.capture src before.image.order a
    let y ← readPair PackageDefinition.capture src before.image.order d
    return (x,y)) = _ at read
  cases n : readPair PackageNeed.capture src before.image.order a with
  | error e => simp [n,Bind.bind,Except.bind] at read
  | ok nr =>
    cases e : readPair PackageDefinition.capture src before.image.order d with
    | error err => simp [n,e,Bind.bind,Except.bind] at read
    | ok dr =>
      simp [n,e,Bind.bind,Except.bind,Pure.pure,Except.pure] at read
      subst data
      have nt := paired_rebase PackageNeed.capture c scheduled n ca (fun a b w _ => needs_shift a b w grows)
      have dt := paired_rebase PackageDefinition.capture c scheduled e cd (fun a b w _ => defs_shift a b w grows)
      change (do
        let x ← readPair PackageNeed.capture _ b.image.order _
        let y ← readPair PackageDefinition.capture _ b.image.order _
        return (x,y)) = _
      rw [order,nt,dt]
      rfl

theorem placed_metadata
    (h : sourcePlacement? true src before .runpath text rx rw relro dyn ri wi li di sym got ss ps = true)
    (u : UsefulInsertion (sourcePlacement_iff.mp h) watch)
    (geom : RehomeRemoval.Geometry (sourcePlacement_iff.mp h))
    (run : TypedGapInsertion.realize src (some (.runpath,text)) = .ok result) :
    let c := sourcePlacement_iff.mp h
    ∃ w, scheduleWithReuse true src before .runpath text = .ok w ∧
      ∃ b : Boundary (w.emit src), result.val = w.emit src ∧
        b.image.order = before.image.order ∧ b.image.header = before.image.header ∧
        b.image.programs = ContextReads.sourcePrograms c ∧
        b.image.sections.rows = ownedRows before (versionLocations c).1 (versionLocations c).2 ∧
        b.image.dynamic.pool = ⟨(versionLocations c).2.address,(versionLocations c).2.offset,(versionLocations c).2.size⟩ ∧
        (∀ tag, tag≠15 ∧ tag≠29 → tag≠5 ∧ tag≠10 →
          selector b.image.dynamic.rows tag = selector before.image.dynamic.rows tag) ∧
        ∀ p : CommonRemoval.Plan (w.emit src), ∀ r ∈ p.writes,
          (versionLocations c).1.offset ≤ r.1 ∧ r.1+r.2 ≤ (versionLocations c).1.offset+
            (requestedDynamicSize before .runpath text-16) := by
  let c := sourcePlacement_iff.mp h
  obtain ⟨w,sched,built,b,_,order,hdr,action,off,_,sect,pool,meaning,_⟩ :=
    construct_boundary c u.document u.symbols u.hashes u.definitions
  obtain ⟨wr,sch,_,prep,_,comp,_,im,imread,_,_,_,_,rows,_⟩ := construct_document c u.document
  cases Except.ok.inj (sched.symm.trans sch)
  cases Except.ok.inj (b.imageRead.symm.trans imread)
  have tags (tag : Nat) (a : tag≠15 ∧ tag≠29) (d : tag≠5 ∧ tag≠10) :
      selector b.image.dynamic.rows tag = selector before.image.dynamic.rows tag := by
    rw [rows]
    exact PathDynamicLaws.rendered_retained_selector prep.property comp.toRenderedDynamic tag a d
  have chosen := RehomeRemoval.emitted before u.elected built b run
  obtain ⟨owner,selected,_,_,width,_⟩ := (GapProgramAction.action_geometry c action u.document.poolNoWrap).2.2
  have ownerEq : b.image.layout.program = owner := by simpa using b.image.layout.programSelected.symm.trans selected
  have wide : b.image.layout.program.fileSize.val = requestedDynamicSize before .runpath text := ownerEq ▸ width
  obtain ⟨first,tail,leading⟩ := RehomeRemoval.leading c geom b hdr off wide pool meaning
  refine ⟨w,sched,b,chosen,order,hdr,?_,?_,pool,tags,?_⟩
  · simp [ContextReads.sourcePrograms,action,Except.toOption]
  · rw [sect]; rfl
  · intro plan
    simpa only [off,wide] using CommonRemoval.writes_inside b b.readback leading plan

theorem public_placed
    (h : sourcePlacement? true src before .runpath text rx rw relro dyn ri wi li di sym got ss ps = true)
    (u : UsefulInsertion (sourcePlacement_iff.mp h) watch)
    (read : captureAt src (ofBoundary before) = .ok data)
    (need : available (sourcePlacement_iff.mp h) .need = true)
    (defs : available (sourcePlacement_iff.mp h) .definition = true)
    (geom : RehomeRemoval.Geometry (sourcePlacement_iff.mp h))
    (run : TypedGapInsertion.realize src (some (.runpath,text)) = .ok result) :
    ∃ b : Boundary result.val, captureAt result.val (ofBoundary b) =
      .ok (movedData (poolWindow (versionLocations (sourcePlacement_iff.mp h)).2) data) ∧
      b.image.header = before.image.header ∧ ∀ plan : CommonRemoval.Plan result.val, ∀ w ∈ plan.writes,
        (versionLocations (sourcePlacement_iff.mp h)).1.offset ≤ w.1 ∧ w.1+w.2 ≤
          (versionLocations (sourcePlacement_iff.mp h)).1.offset + (requestedDynamicSize before .runpath text - 16) := by
  let c := sourcePlacement_iff.mp h
  obtain ⟨w,sch,b,target,order,hdr,ps,sht,pool,tags,bounds⟩ := placed_metadata h u geom run
  rw [target]
  refine ⟨b,capture_placed c sch b order _ read need defs (realized_election c b ?_ ps sht pool tags),hdr,bounds⟩
  simp [ProgramSchedule.emit,ScheduleMaterialization.eagerBuffer_eq]
end ElfDenotation.PackageVersions
