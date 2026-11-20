import EagerPlanGeometry
import FramedRunpathObservation

namespace ElfDenotation.EagerVersym
-- Distinct public callers elect their own relocation-name profile.
set_option linter.concreteInstances false
open Growth LocalRoles RoleCore TypedRelocations RuntimeRoles RuntimeSymbolBindings

variable [RelocationNames.QueryPolicy]

def set (src : Buffer) (text : Text) :=
  RelocationNames.setWith src text (fun p => permits p.roles)

abbrev Ready (src : Buffer) (text : Text) :=
  RelocationNames.Ready src text (fun p => permits p.roles)

abbrev SameRead (reader : Buffer → Except String α) (src dst : Buffer) :=
  ∃ value, reader src = .ok value ∧ reader dst = .ok value

def Effect (src dst : Buffer) (text : Text) : Prop :=
  RelocationNames.Effect src dst text ∧
    SameRead RelocationNames.roleRows src dst ∧ SameRead EagerVersym.observe src dst

omit [RelocationNames.QueryPolicy] in
private theorem shapeRows (rs : Option (Range src order ps role)) :
    (roleData rs).toList.flatMap (·.2.2) = RelocationNames.optionRows rs := by cases rs <;> rfl

theorem retained (p : RelocationNames.Plan src) (idx : Fin (256^8))
    (targetInput : readInput dst = .ok (append p.input idx))
    (base : RelocationNames.clear p writes = true) (checked : permits p.roles writes = true)
    (fr : SymbolRunpathChoice.Framed src dst writes) :
    SameRead RelocationNames.roleRows src dst ∧ SameRead EagerVersym.observe src dst := by
  obtain ⟨v,cap,main,plt⟩ := plan_views p idx targetInput base fr
  have oldCap := RelocationNames.capture_view p.roles
  refine ⟨?_,observe_appended p.roles v idx oldCap cap p.inputRead targetInput main plt checked fr⟩
  have m := congrArg (fun o : Option RoleData => o.toList.flatMap (·.2.2)) main
  have t := congrArg (fun o : Option RoleData => o.toList.flatMap (·.2.2)) plt
  simp only [shapeRows] at m t
  change RelocationNames.mainRows v = RelocationNames.mainRows p.roles at m
  change RelocationNames.pltRows v = RelocationNames.pltRows p.roles at t
  exact ⟨(RelocationNames.mainRows p.roles,RelocationNames.pltRows p.roles),by simp only [RelocationNames.roleRows,oldCap,Bind.bind,Except.bind,Pure.pure,Except.pure],
    by simp only [RelocationNames.roleRows,cap,Bind.bind,Except.bind,Pure.pure,Except.pure,m,t]⟩

theorem sound (ran : set src text = .ok result) : Effect src result.target text := by
  exact RelocationNames.setWith_observation (fun p idx _ {_} read base safe fr =>
    retained p idx read base safe fr) ran

theorem useful (ready : Ready src text) :
    ∃ result, set src text = .ok result ∧ Effect src result.target text := by
  obtain ⟨r,ran⟩ := RelocationNames.setWith_success ready
  exact ⟨r,ran,sound ran⟩
end ElfDenotation.EagerVersym
