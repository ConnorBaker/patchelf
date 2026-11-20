import IndependentRemoval
namespace ElfDenotation.StableRemoval
open Growth LocalRoles RoleCore
open CommonRemoval (Effect Plan)

inductive Policy | identity | changed (how : CommonRemoval.Policy) deriving Repr
structure Result (src : Buffer) where
  target : Buffer
  policy : Policy
  effect : Effect src target

/-- Identity follows from the actual denotation's empty path list. -/
theorem unchanged (observed : SymbolRunpathChoice.observe src = .ok (([],others),names)) : Effect src src :=
  ⟨(([],others),names),observed,observed⟩

def remove (src : Buffer) : Except String (Result src) := do
  let ⟨view,h⟩ ← MonadAttach.attach (SymbolRunpathChoice.observe src)
  match paths : view.1.1 with
  | [] => return ⟨src,.identity,by
      have hread : SymbolRunpathChoice.observe src = .ok view := h
      obtain ⟨⟨ps,other⟩,names⟩ := view
      cases paths
      exact unchanged hread⟩
  | _::_ =>
    let r ← CommonRemoval.remove src
    return ⟨r.target,.changed r.policy,r.effect⟩

theorem empty (observed : SymbolRunpathChoice.observe src = .ok (([],others),names)) :
    remove src = .ok ⟨src,.identity,unchanged observed⟩ := by
  simp only [remove,SharedLoadGeometry.attach_ok _ observed,Bind.bind,Except.bind,Pure.pure,Except.pure]

/-- Every successful result admits another invocation whose entire buffer is identical. -/
theorem again (r : Result src) : ∃ s, remove r.target = .ok s ∧ s.target = r.target ∧ s.policy = .identity := by
  obtain ⟨_,_,new⟩ := r.effect
  exact ⟨_,empty new,rfl,rfl⟩

theorem changed (h : CommonRemoval.remove src = .ok r)
    (observed : SymbolRunpathChoice.observe src = .ok ((path::paths,others),names)) :
    remove src = .ok ⟨r.target,.changed r.policy,r.effect⟩ := by
  simp only [remove,SharedLoadGeometry.attach_ok _ observed,h,Bind.bind,Except.bind,Pure.pure,Except.pure]

def Useful (src : Buffer) : Prop :=
  (∃ names others, SymbolRunpathChoice.observe src = .ok (([],others),names)) ∨ Nonempty (Plan src)

theorem useful (admitted : Useful src) : ∃ r, remove src = .ok r ∧ Effect src r.target := by
  unfold Useful at admitted
  rcases admitted with ⟨_,_,h⟩|⟨plan⟩
  · exact ⟨_,empty h,unchanged h⟩
  · obtain ⟨p⟩ := plan
    obtain ⟨r,h,old,source,_⟩ := CommonRemoval.useful p
    obtain ⟨⟨paths,others⟩,names⟩ := old
    cases paths with
    | nil => exact ⟨_,empty source,unchanged source⟩
    | cons path paths => exact ⟨_,changed h source,r.effect⟩
end ElfDenotation.StableRemoval
