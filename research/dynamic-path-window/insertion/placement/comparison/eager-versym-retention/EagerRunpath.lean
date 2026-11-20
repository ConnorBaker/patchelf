import EagerPlanGeometry
import RelocationPublic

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

private theorem retained (p : RelocationNames.Plan src) (idx : Fin (256^8))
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
  obtain ⟨p,c,hs|hf⟩ := RelocationNames.selected_branch ran
  all_goals
    have observed := RelocationNames.observe_plan p
    refine ⟨⟨result.effect,_,observed,(RelocationNames.setWith_retains ran).trans observed⟩,?_⟩
    have eqInputs := Except.ok.inj (c.inputRead.symm.trans p.inputRead)
  · obtain ⟨idx,fr,read⟩ := RelocationNames.stored_framed c hs.1
    rw [eqInputs] at fr read
    exact retained p idx read hs.2.2 hs.2.1 fr
  · obtain ⟨idx,pool,old,fr,read⟩ := RelocationNames.fresh_framed c hf.1
    rw [eqInputs] at old fr read
    have coords := RelocationNames.symbols_pool p.input pool p.symbolsRead old
    have ranges : RelocationNames.freshRanges p text = SymbolRunpathChoice.freshWrites p.input pool text := by
      simp only [RelocationNames.freshRanges,SymbolRunpathChoice.freshWrites,
        SingleSourceNewText.textPosition,SingleSourceNewText.poolIndex,coords.1,coords.2]
    rw [←ranges] at fr
    exact retained p idx read hf.2.2 hf.2.1 fr

theorem useful (ready : Ready src text) :
    ∃ result, set src text = .ok result ∧ Effect src result.target text := by
  obtain ⟨r,ran⟩ := RelocationNames.setWith_success ready
  exact ⟨r,ran,sound ran⟩
end ElfDenotation.EagerVersym
