import PlacedRelocationProfile
import PlacedRoleGeometry
import RoleQueryInputs
namespace ElfDenotation.RelocationNames
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore TypedRelocations RuntimeSymbolBindings
open TypedGapInsertion GapInsertion UsefulConstruction NameOnly.RuntimeCore SharedDocument
set_option linter.concreteInstances false
variable [QueryPolicy]

theorem public_queries
    (h : sourcePlacement? true src before .runpath text rx rw relro dyn ri wi li di sym got ss ps = true)
    (u : UsefulInsertion (sourcePlacement_iff.mp h) watch)
    (roles : RuntimeRoles.discover src before.image.order before.image.programs before.image.dynamic.rows = .ok (m,p))
    (mc : ∀ r, m=some r → rangeReady (sourcePlacement_iff.mp h) r)
    (pc : ∀ r, p=some r → rangeReady (sourcePlacement_iff.mp h) r)
    (profile : supported before.image.dynamic.rows = true)
    (ent : selector before.image.dynamic.rows 11 = .ok (some 24))
    (table : selector before.image.dynamic.rows 6 = .ok (some address))
    (queries : ∀ rows ∈ [optionRows m,optionRows p], rows.all QueryPolicy.supported = true ∧
      ∀ n ∈ ordinals rows, demandReady (sourcePlacement_iff.mp h) address n) :
    ∃ result, TypedGapInsertion.realize src (some (.runpath,text)) = .ok result ∧
      geometry result.val = geometry src ∧ ∃ value, observe src = .ok value ∧ observe result.val = .ok value := by
  obtain ⟨result,run,_,geom⟩ := public_role_geometry h u roles mc pc
  let c := sourcePlacement_iff.mp h
  obtain ⟨w,hw,construct,prep,_,comp,_,programs,payload,_,action,header,pr,_,de,rows,pool,_,meaning,_⟩ :=
    construct_read_prefix c u.document.geometry u.document.poolNoWrap u.document.opaqueMapping
  obtain ⟨owner,selected,_⟩ := (GapProgramAction.action_geometry c action u.document.poolNoWrap).2.2
  obtain ⟨wr,sched,_,b,_⟩ := construct_boundary c u.document u.symbols u.hashes u.definitions
  have wh := Except.ok.inj (sched.symm.trans hw)
  subst wr
  have target := RehomeRemoval.emitted before u.elected construct b run
  refine ⟨result,run,geom,?_⟩
  rw [target] at geom ⊢
  have source := source_row_stages before
  have old : readInput src = .ok (ofBoundary before) :=
    of_reads source.1 before.programsRead before.image.layout.programSelected source.2.1
  let next : Input := ⟨before.image.order,before.image.header,programs,owner,payload.rows⟩
  have fresh : readInput (w.emit src) = .ok next := of_reads header pr selected (SharedDynamicFormat.decode_sound _ de).1
  have nextTag (tag : Nat) (p : tag ≠ 15 ∧ tag ≠ 29) (q : tag ≠ 5 ∧ tag ≠ 10) :
      selector next.rows tag = selector before.image.dynamic.rows tag := by
    dsimp only [next]
    rw [rows]
    exact PathDynamicLaws.rendered_retained_selector prep.property comp.toRenderedDynamic tag p q
  have newPool : payload.pool = ⟨(versionLocations c).2.address,(versionLocations c).2.offset,(versionLocations c).2.size⟩ := by
    rw [pool]
    have size := prep.property.pool_size
    change prep.val.pool.bytes.size = requestedPoolSize before .runpath text at size
    rw [size]
  have os := read_symbolsAt (ofBoundary before) ent table (SharedDynamicFormat.decode_sound _ (OrderedDynamicDecode.source_dynamic before)).2.1
  have ns := read_symbolsAt next ((nextTag 11 (by decide) (by decide)).trans ent)
    ((nextTag 6 (by decide) (by decide)).trans table) (SharedDynamicFormat.decode_sound _ de).2.1
  rw [newPool] at ns
  apply queries_of_geometry geom old fresh os ns profile (emitted_profile c de meaning profile) roles
  intro rs member
  obtain ⟨supported,ready⟩ := queries rs member
  refine ⟨supported,fun n mem => placed_demand c hw next rfl ?_ (ready n mem)⟩
  dsimp only [next]
  simp [ContextReads.sourcePrograms,action,Except.toOption]
end ElfDenotation.RelocationNames
