import RolePlacementOperations
namespace ElfDenotation.RelocationNames
open Growth LocalRoles RoleCore TypedRelocations RuntimeSymbolBindings
set_option linter.concreteInstances false
variable [QueryPolicy]
def priorQualify (src : Buffer) : Except String (PLift (RemovalSuccess src)) := do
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

theorem qualification_eq (src : Buffer) : qualifyRemove src = priorQualify src := by
  cases p : prepare src with
  | error e => simp [qualifyRemove,priorQualify,selectRemove,p,Bind.bind,Except.bind,Except.map]
  | ok plan =>
    cases v : MonadAttach.attach (SymbolRunpathChoice.observe src) with
    | error e => simp [qualifyRemove,priorQualify,selectRemove,p,v,Bind.bind,Except.bind,Except.map]
    | ok view =>
      rcases view with ⟨⟨⟨paths,others⟩,names⟩,read⟩
      cases paths with
      | nil => simp [qualifyRemove,priorQualify,selectRemove,p,v,Bind.bind,Except.bind,Except.map,Pure.pure,Except.pure]
      | cons head tail =>
        cases q : MonadAttach.attach (CommonRemoval.qualify src) with
        | error e => simp [qualifyRemove,priorQualify,selectRemove,p,v,q,Bind.bind,Except.bind,Except.map]
        | ok physical =>
          by_cases h : clear plan physical.val.writes = true <;>
            simp [qualifyRemove,priorQualify,selectRemove,p,v,q,h,Bind.bind,Except.bind,Except.map,Pure.pure,Except.pure]; rfl
end ElfDenotation.RelocationNames

namespace ElfDenotation.RolePlacementOperations
open Growth LocalRoles RoleCore RelocationNames
local instance : QueryPolicy := aarch64Names
theorem remove_eq_prior_replay (src : Buffer) :
    (remove src).map Subtype.val = (do let _ ← priorQualify src; StableRemoval.remove src) := by
  rw [← qualification_eq]
  cases h : selectRemove src with
  | error e => simp [remove,qualifyRemove,h,Except.map,Bind.bind,Except.bind]
  | ok r => simp [remove,qualifyRemove,h,Except.map,Bind.bind,Except.bind,r.property.1]
end ElfDenotation.RolePlacementOperations
