import PlacedRelocationRange
import RoleGeometryTransport
import RehomeRemovalOutput
namespace ElfDenotation.RelocationNames
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore TypedRelocations RuntimeSymbolBindings
open TypedGapInsertion GapInsertion UsefulConstruction NameOnly.RuntimeCore

private theorem read_geometry (hh : RuntimeRoles.runtimeHeader file = .ok (o,h))
    (hp : RuntimeRoles.readPrograms file o h = .ok programs)
    (hd : RuntimeRoles.readDynamic file o programs = .ok rows)
    (roles : RuntimeRoles.discover file o programs rows = .ok (m,p)) :
    geometry file = .ok (roleGeometry m,roleGeometry p) := by
  simp only [geometry,RuntimeRoles.capture,SharedLoadGeometry.attach_ok _ hh,
    SharedLoadGeometry.attach_ok _ hp,SharedLoadGeometry.attach_ok _ hd,SharedLoadGeometry.attach_ok _ roles,
    Bind.bind,Except.bind,Pure.pure,Except.pure]

def rangeReady
    (c : PlacementConditions true src before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (r : RuntimeRoles.Range src before.image.order before.image.programs role) : Prop :=
  mapped (RuntimeRoles.segments (ContextReads.sourcePrograms c)) r.extent.address r.extent.size = .ok r.extent.offset ∧
    rehomeSpan c r.extent.offset r.extent.size = true

/-- Useful source placement, actual old roles, and source-only range geometry
suffice for the same public rehome to retain both complete typed role views. -/
theorem public_role_geometry
    (qualified : sourcePlacement? true src before .runpath text rx rw relro dyn ri wi li di sym got ss ps = true)
    (u : UsefulInsertion (sourcePlacement_iff.mp qualified) watch)
    (roles : RuntimeRoles.discover src before.image.order before.image.programs before.image.dynamic.rows = .ok (m,p))
    (mc : ∀ r, m=some r → rangeReady (sourcePlacement_iff.mp qualified) r)
    (pc : ∀ r, p=some r → rangeReady (sourcePlacement_iff.mp qualified) r) :
    ∃ result, TypedGapInsertion.realize src (some (.runpath,text)) = .ok result ∧
      geometry src = .ok (roleGeometry m,roleGeometry p) ∧ geometry result.val = geometry src := by
  let c := sourcePlacement_iff.mp qualified
  obtain ⟨w,hw,construct,prep,_,comp,_,programs,payload,_,action,header,pr,_,de,rows,_,_⟩ :=
    construct_read_prefix c u.document.geometry u.document.poolNoWrap u.document.opaqueMapping
  have prog : ContextReads.sourcePrograms c = programs := by simp [ContextReads.sourcePrograms,action,Except.toOption]
  obtain ⟨_,selected,_⟩ := (GapProgramAction.action_geometry c action u.document.poolNoWrap).2.2
  have dynRead := (SharedDynamicFormat.decode_sound _ de).1
  have selectors (tag : Nat) (member : tag ∈ [7,8,9,23,2,20]) :
      RuntimeRoles.selector payload.rows tag = RuntimeRoles.selector before.image.dynamic.rows tag := by
    rw [rows]
    have supported : (tag ≠ 15 ∧ tag ≠ 29) ∧ (tag ≠ 5 ∧ tag ≠ 10) := by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
      rcases member with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact PathDynamicLaws.rendered_retained_selector prep.property comp.toRenderedDynamic tag supported.1 supported.2
  have transport {role} (r : RuntimeRoles.Range src before.image.order before.image.programs role)
      (available : rangeReady c r) : ∃ f, RuntimeRoles.readRange (w.emit src) before.image.order programs role
        r.extent.address r.extent.size = .ok f ∧ f.rows = r.rows := by
    rw [←prog]
    exact emitted_relocation_range c hw r available.1 available.2
  obtain ⟨a,b,new,am,bp⟩ := discover_transport roles selectors (fun r h => transport r (mc r h))
    (fun r h => transport r (pc r h))
  have source := source_row_stages before
  have old := read_geometry source.1 before.programsRead
    ((dynamic_eq _ _ _ _ before.image.layout.programSelected).trans source.2.1) roles
  have after := read_geometry header pr ((dynamic_eq _ _ _ _ selected).trans dynRead) new
  obtain ⟨result,run⟩ := realize_useful qualified watch u
  obtain ⟨w',sched',_,boundary,_⟩ := construct_boundary c u.document u.symbols u.hashes u.definitions
  have wh := Except.ok.inj (sched'.symm.trans hw)
  subst w'
  have eq := RehomeRemoval.emitted before u.elected construct boundary run
  exact ⟨_,run,old,by rw [eq,after,am,bp,old]⟩
end ElfDenotation.RelocationNames
