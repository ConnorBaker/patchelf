import EagerPlanGeometry
import RelocationPlanFrame
namespace ElfDenotation.RelocationNames
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore TypedRelocations RuntimeSymbolBindings
open NameOnly.RuntimeCore
set_option linter.concreteInstances false

theorem view_input_fields (v : RuntimeRoles.View src) (hit : readInput src = .ok input) :
    v.order=input.order ∧ v.header=input.header ∧ v.programs=input.programs ∧ v.entries=input.rows := by
  obtain ⟨hh,hp,hd⟩ := input_stages hit
  rcases v with ⟨o,h,ps,rs,m,t,vh,vp,vd,vr⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (vh.symm.trans hh))
  cases Except.ok.inj (vp.symm.trans hp)
  cases Except.ok.inj (vd.symm.trans hd)
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Re-elect a complete queried source Plan from the actual appended file;
no successful target qualification is assumed. -/
theorem appended_plan [QueryPolicy] (p : Plan src) (idx : Fin (256^8))
    (targetInput : readInput dst = .ok (append p.input idx))
    (checked : clear p writes = true) (frame : SymbolRunpathChoice.Framed src dst writes) :
    ∃ q : Plan dst, q.input=append p.input idx ∧ q.sym=p.sym ∧ q.main=p.main ∧ q.plt=p.plt ∧
      EagerVersym.roleData q.roles.main=EagerVersym.roleData p.roles.main ∧
      EagerVersym.roleData q.roles.plt=EagerVersym.roleData p.roles.plt := by
  obtain ⟨v,cap,gm,gt⟩ := EagerVersym.plan_views p idx targetInput checked frame
  have rows {f : Buffer} {o : ByteOrder} {ps : List RuntimeRoles.Program} {role : RuntimeRoles.Role}
      (r : Option (RuntimeRoles.Range f o ps role)) :
      (EagerVersym.roleData r).toList.flatMap (·.2.2) = optionRows r := by cases r <;> rfl
  have em := congrArg (fun x : Option EagerVersym.RoleData => x.toList.flatMap (·.2.2)) gm
  have et := congrArg (fun x : Option EagerVersym.RoleData => x.toList.flatMap (·.2.2)) gt
  simp only [rows] at em et
  have prof : supported v.entries = true := by
    rw [(view_input_fields v targetInput).2.2.2,supported_append]
    rw [←(view_input_fields p.roles p.inputRead).2.2.2]
    exact p.profile
  have split := Bool.and_eq_true_iff.mp checked
  have mc : demandsClear p.sym p.main writes=true := by
    apply List.all_eq_true.mpr
    intro w hw
    exact List.all_eq_true.mpr fun d hd => List.all_eq_true.mp
      (List.all_eq_true.mp split.2 w hw) d (List.mem_append_left _ hd)
  have tc : demandsClear p.sym p.plt writes=true := by
    apply List.all_eq_true.mpr
    intro w hw
    exact List.all_eq_true.mpr fun d hd => List.all_eq_true.mp
      (List.all_eq_true.mp split.2 w hw) d (List.mem_append_right _ hd)
  let q : Plan dst := ⟨v,append p.input idx,p.sym,p.main,p.plt,prof,targetInput,
    symbols_append p.input idx frame.1 p.symbolsRead,
    by change readDemands dst (append p.input idx) p.sym (optionRows v.main)=.ok p.main
       rw [em]
       exact readDemands_frame p.input p.sym p.mainRead (symbols_fit p.symbolsRead) mc frame idx,
    by change readDemands dst (append p.input idx) p.sym (optionRows v.plt)=.ok p.plt
       rw [et]
       exact readDemands_frame p.input p.sym p.pltRead (symbols_fit p.symbolsRead) tc frame idx⟩
  exact ⟨q,rfl,rfl,rfl,rfl,gm,gt⟩
end ElfDenotation.RelocationNames
