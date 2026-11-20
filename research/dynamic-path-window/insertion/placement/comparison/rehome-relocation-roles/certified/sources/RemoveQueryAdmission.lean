import RemovedRelocationNames
import RelocationUseful
namespace ElfDenotation.RelocationNames
open Growth LocalRoles RoleCore TypedRelocations RuntimeSymbolBindings

set_option linter.concreteInstances false
variable [QueryPolicy]

def RemovalSuccess (src : Buffer) : Prop :=
  ∃ result, StableRemoval.remove src = .ok result ∧ geometry result.target = geometry src ∧
    ∃ value, observe src = .ok value ∧ observe result.target = .ok value

theorem remove_of_plans (p : Plan src) (physical : CommonRemoval.Plan src)
    (selected : CommonRemoval.qualify src = .ok physical)
    (present : SymbolRunpathChoice.observe src = .ok ((path::paths,others),declared))
    (cert : clear p physical.writes = true) : RemovalSuccess src := by
  rcases p with ⟨v,input,sym,ms,ps,profile,hi,sy,hm,hp⟩
  rcases v with ⟨o,h,programs,entries,main,plt,vh,vp,vd,vr⟩
  obtain ⟨ih,ip,id⟩ := input_stages hi
  have eq := Except.ok.inj (vh.symm.trans ih)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  cases Except.ok.inj (vp.symm.trans ip)
  cases Except.ok.inj (vd.symm.trans id)
  obtain ⟨both,names⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨mainClear,pltClear⟩ := Bool.and_eq_true_iff.mp both
  have mc (r) (eq : main=some r) := List.all_eq_true.mp mainClear r (by simp [eq])
  have pc (r) (eq : plt=some r) := List.all_eq_true.mp pltClear r (by simp [eq])
  obtain ⟨first,run,_,rows⟩ := public_removed_geometry hi present physical selected vr mc pc
  obtain ⟨second,again,original,target⟩ := removed_name_queries hi present physical selected vr mc pc profile sy hm hp
    (by
      apply List.all_eq_true.mpr
      intro w hw
      exact List.all_eq_true.mpr fun d m => List.all_eq_true.mp (List.all_eq_true.mp names w hw) d (List.mem_append_left _ m))
    (by
      apply List.all_eq_true.mpr
      intro w hw
      exact List.all_eq_true.mpr fun d m => List.all_eq_true.mp (List.all_eq_true.mp names w hw) d (List.mem_append_right _ m))
  cases Except.ok.inj (run.symm.trans again)
  exact ⟨_,run,rows,_,original,target⟩

def qualifyRemove (src : Buffer) : Except String (PLift (RemovalSuccess src)) := do
  let p ← prepare src
  let view ← MonadAttach.attach (SymbolRunpathChoice.observe src)
  match h : view.val with
  | (([],others),declared) =>
    return ⟨by
      have read := view.property.trans (congrArg Except.ok h)
      have old : observe src = .ok (names p.main,names p.plt) := by
        simp only [observe,capture_view p.roles,p.profile,p.inputRead,p.symbolsRead,p.mainRead,p.pltRead,
          require,↓reduceIte,Bind.bind,Except.bind,Pure.pure,Except.pure]
      exact ⟨_,StableRemoval.empty read,rfl,_,old,old⟩⟩
  | ((_::_,_),_) =>
    let physical ← MonadAttach.attach (CommonRemoval.qualify src)
    if holds : clear p physical.val.writes then
      return ⟨remove_of_plans p physical.val physical.property (view.property.trans (congrArg Except.ok h)) holds⟩
    else throw "removal write overlaps elected RELA or queried name resources"
end ElfDenotation.RelocationNames
