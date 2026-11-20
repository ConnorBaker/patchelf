import NeededAction

namespace Patchelf.Research.RawNeeded
open Patchelf.Elf ClassView StoredNeeded

structure RemovalSource (src : ByteArray) (requests : List ByteArray) where
  nonempty : requests.isEmpty = false
  plan : NeededRemovalPlan src
  prepared : planNeededRemoval src requests false = .ok plan
  effect : Soname.ActionReadback plan.source src plan.words (removeAction requests)
  before : effect.before = [plan.before,plan.before]
  changed : (keptDynamicStrings requests false plan.before == plan.before) = false

/-- The qualifier reuses the actual source-only compaction assignments. -/
def qualifyRemoval (src : ByteArray) (requests : List ByteArray) : Except String (RemovalSource src requests) := do
  let ⟨nonempty⟩ ← Soname.demand (requests.isEmpty = false) "empty request set"
  let ⟨plan,prepared⟩ ← marked (planNeededRemoval src requests false)
  let expected := keptDynamicStrings requests false plan.before
  let effect ← Soname.qualifyAction plan.source src plan.words (removeAction requests)
    (·-(plan.before.size-expected.size)) plan.selected
  let ⟨before⟩ ← Soname.demand (effect.before = [plan.before,plan.before]) "independent original views differ"
  let ⟨changed⟩ ← Soname.demand ((expected == plan.before) = false) "request removes no source occurrence"
  return ⟨nonempty,plan,prepared,effect,before,changed⟩

private local instance : ReflBEq ByteArray where
  rfl := by rintro ⟨xs⟩; change (xs == xs) = true; simp

theorem remove_computes (s : RemovalSource src requests) :
    removeDynamicStringsBytes src requests false = .ok (emit src s.plan.words) := by
  have effect := s.effect.target
  rw [s.before] at effect
  have both :
      s.plan.source.dynamicStrings (emit src s.plan.words) = .ok (keptDynamicStrings requests false s.plan.before) ∧
      runtimeStrings s.plan.source (emit src s.plan.words) = .ok (keptDynamicStrings requests false s.plan.before) := by
    cases linked : s.plan.source.dynamicStrings (emit src s.plan.words) with
    | error e => simp [View.stringRoles,linked,bind,Except.bind] at effect
    | ok l =>
      cases runtime : runtimeStrings s.plan.source (emit src s.plan.words) with
      | error e => simp [View.stringRoles,s.effect.direct,linked,runtime,bind,Except.bind] at effect
      | ok r =>
        simp [View.stringRoles,s.effect.direct,linked,runtime,bind,Except.bind,pure,Except.pure] at effect
        exact ⟨congrArg Except.ok effect.1,congrArg Except.ok effect.2⟩
  simp [removeDynamicStringsBytes,s.nonempty,s.prepared,s.changed,s.effect.targetView,both.1,both.2,
    need,bind,Except.bind,pure,Except.pure]

theorem remove_empty : removeDynamicStringsBytes src [] false = .ok src := by
  simp [removeDynamicStringsBytes,pure,Except.pure]

theorem remove_unchanged (prepared : planNeededRemoval src requests false = .ok plan)
    (unchanged : (keptDynamicStrings requests false plan.before == plan.before) = true) :
    removeDynamicStringsBytes src requests false = .ok src := by
  by_cases empty : requests.isEmpty
  · simp [removeDynamicStringsBytes,empty,pure,Except.pure]
  · simp [removeDynamicStringsBytes,empty,prepared,unchanged,bind,Except.bind,pure,Except.pure]

/-- All future observations are derived from the original-source qualifier. -/
theorem useful_remove (admit : (qualifyRemoval src requests).isOk = true) :
    ∃ (out : ByteArray) (s : RemovalSource src requests),
      qualifyRemoval src requests = .ok s ∧ removeDynamicStringsBytes src requests false = .ok out ∧
      (do let v ← view src; v.stringRoles src) = .ok s.effect.before ∧
      (do let v ← view out; v.stringRoles out) = .ok (s.effect.before.map (keptDynamicStrings requests false)) ∧
      out.size = src.size := by
  cases qualified : qualifyRemoval src requests with
  | error e => simp [qualified,Except.isOk,Except.toBool] at admit
  | ok s =>
    refine ⟨emit src s.plan.words,s,rfl,remove_computes s,?_,?_,emit_size⟩
    · simp [s.plan.selected,s.effect.source,bind,Except.bind]
    · simp [s.effect.targetView,s.effect.target,bind,Except.bind]

#print axioms useful_remove

end Patchelf.Research.RawNeeded
