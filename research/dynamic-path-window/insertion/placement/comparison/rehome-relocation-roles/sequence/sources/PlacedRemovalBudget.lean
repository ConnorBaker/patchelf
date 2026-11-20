import RehomeQualifiedEvidence
import RemovalPlanBudget
import PlacedPublicQueries
import ThreePolicyRemoval
namespace ElfDenotation.RelocationNames
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedDocument DirectBoundary
open TypedRelocations RuntimeSymbolBindings NameOnly.RuntimeCore TypedGapInsertion GapInsertion UsefulConstruction
set_option linter.concreteInstances false
variable [QueryPolicy]

theorem budget_admits (plan : Plan dst) (b : Boundary dst) (g : CommonRemoval.Leading b first tail)
    (physical : CommonRemoval.Plan dst)
    (present : SymbolRunpathChoice.observe dst = .ok ((path::rest,others),declared))
    (geo : geometry dst = .ok (main,plt))
    (tab : selector b.image.dynamic.rows 6 = .ok (some address))
    (ent : selector b.image.dynamic.rows 11 = .ok (some 24))
    (gm : groupBudget b.image.programs address b.image.layout.program.offset.val
      (b.image.layout.program.fileSize.val-16) main = true)
    (gp : groupBudget b.image.programs address b.image.layout.program.offset.val
      (b.image.layout.program.fileSize.val-16) plt = true) :
    ∃ evidence, qualifyRemove dst = .ok evidence := by
  have read := (CommonRemoval.lead_reads b g).1
  have input : plan.input = ofBoundary b := Except.ok.inj (plan.inputRead.symm.trans read)
  have observed := read_symbolsAt (ofBoundary b) ent tab
    (SharedDynamicFormat.decode_sound _ (OrderedDynamicDecode.source_dynamic b)).2.1
  have psym := plan.symbolsRead
  rw [input] at psym
  have sym := Except.ok.inj (psym.symm.trans observed)
  obtain ⟨hd,hp,_⟩ := input_stages plan.inputRead
  have pair := Prod.mk.inj (Except.ok.inj (hd.symm.trans plan.roles.headerObserved))
  rw [pair.1,pair.2] at hp
  have progs : plan.roles.programs = b.image.programs := (Except.ok.inj (plan.roles.programsObserved.symm.trans hp)).trans
    (congrArg Input.programs input)
  rw [geometry,capture_view plan.roles] at geo
  have eq := Prod.mk.inj (Except.ok.inj geo)
  apply admits_present plan physical present
  intro chosen
  apply budget_clear plan (lo:=b.image.layout.program.offset.val) (len:=b.image.layout.program.fileSize.val-16)
  · rw [eq.1,progs,sym]; exact gm
  · rw [eq.2,progs,sym]; exact gp
  · rw [sym]; exact g.pool
  · exact CommonRemoval.writes_inside b b.readback g chosen

/-- Numeric planned ranges and source-role rows suffice after both file and symbol-pool moves. -/
theorem rehome_remove_admission
    (h : sourcePlacement? true src before .runpath text rx rw relro dyn ri wi li di sym got ss ps = true)
    (u : UsefulInsertion (sourcePlacement_iff.mp h) watch)
    (geom : RehomeRemoval.Geometry (sourcePlacement_iff.mp h))
    (symbols : RehomeReferences.SymbolClear before (versionLocations (sourcePlacement_iff.mp h)).1
      (versionLocations (sourcePlacement_iff.mp h)).2 (requestedDynamicSize before .runpath text-16) = true)
    (roles : RuntimeRoles.discover src before.image.order before.image.programs before.image.dynamic.rows = .ok (m,p))
    (ent : selector before.image.dynamic.rows 11 = .ok (some 24))
    (table : selector before.image.dynamic.rows 6 = .ok (some address))
    (groups : ∀ rs ∈ [roleGeometry m,roleGeometry p], groupBudget (ContextReads.sourcePrograms (sourcePlacement_iff.mp h))
      address (versionLocations (sourcePlacement_iff.mp h)).1.offset (requestedDynamicSize before .runpath text-16) rs = true)
    (core : qualifyRehome true src text = .ok proof) :
    ∃ r, TypedGapInsertion.realize src (some (.runpath,text)) = .ok r ∧
      ∃ evidence, qualifyRemove r.val = .ok evidence := by
  let c := sourcePlacement_iff.mp h
  obtain ⟨r,run,⟨physical⟩⟩ := ThreePolicyRemoval.rehome_plan h u geom symbols
  obtain ⟨s,yes,ge,q⟩ := proof.down
  cases Except.ok.inj (yes.symm.trans run)
  obtain ⟨_,_,queried⟩ := q rfl
  obtain ⟨_,_,_,present⟩ := strong_of_qualified core run
  obtain ⟨plan⟩ := plan_of_observation queried
  obtain ⟨w,sch,built,b,br,_,hdr,act,off,_,_,pool,meaning,_⟩ := construct_boundary c u.document u.symbols u.hashes u.definitions
  obtain ⟨chosen,selected,_,_,width,_⟩ := (GapProgramAction.action_geometry c act u.document.poolNoWrap).2.2
  have owner : b.image.layout.program = chosen := by simpa using b.image.layout.programSelected.symm.trans selected
  have wide : b.image.layout.program.fileSize.val = requestedDynamicSize before .runpath text := owner ▸ width
  obtain ⟨first,tail,g⟩ := RehomeRemoval.leading c geom b hdr off wide pool meaning
  have target := RehomeRemoval.emitted before u.elected built b run
  obtain ⟨wr,sch',_,prep,_,comp,_,im,imread,_,_,_,_,rows,_⟩ := construct_document c u.document
  cases Except.ok.inj (sch.symm.trans sch')
  cases Except.ok.inj (b.imageRead.symm.trans imread)
  have retained (tag : Nat) (a : tag≠15 ∧ tag≠29) (d : tag≠5 ∧ tag≠10) :
      selector b.image.dynamic.rows tag = selector before.image.dynamic.rows tag := by
    rw [rows]
    exact PathDynamicLaws.rendered_retained_selector prep.property comp.toRenderedDynamic tag a d
  refine ⟨_,run,?_⟩
  rw [target] at physical present plan ge ⊢
  have source := source_row_stages before
  have gg := read_geometry source.1 before.programsRead
    ((dynamic_eq _ _ _ _ before.image.layout.programSelected).trans source.2.1) roles
  apply budget_admits plan b g physical present (ge.trans gg)
    ((retained 6 (by decide) (by decide)).trans table) ((retained 11 (by decide) (by decide)).trans ent)
  all_goals rw [off,wide,show b.image.programs=ContextReads.sourcePrograms c by simp [ContextReads.sourcePrograms,act,Except.toOption]]
  · exact groups _ List.mem_cons_self
  · exact groups _ (by simp)

end ElfDenotation.RelocationNames
