import FitPrior
import PlanVariant
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI ResolutionCache.Phases
namespace CacheFitImage.TwoMode

theorem stageVariant_prior (h : stageFrom force src text dest a mid parsed = .ok out) :
    stageVariant force src text dest a mid parsed = .ok out := by
  unfold stageFrom at h
  unfold stageVariant
  apply keepBind h
  rintro ⟨roles,fresh,view⟩ h
  apply changeBind h
  exact fun _ => fitVariant_prior

theorem actionVariant_prior (h : actionSource force prod src text pe dest files = .ok out) :
    actionVariant force prod src text pe dest files = .ok out := by
  unfold actionSource at h
  unfold actionVariant
  generalize ha : sourceReady src pe.elf = oa at h ⊢
  rcases oa with _ | a
  · cases h
  dsimp only at h ⊢
  generalize hm : typedReadSource src a.x.val a.valid a.enough pe.elf pe.isValid a.n = om at h ⊢
  rcases om with _ | ⟨mid,parsed⟩
  · cases h
  apply changeBind h
  exact fun _ => stageVariant_prior

private theorem optKeep {x : Option α} {f g : α → Option β} {b} (h : (x >>= f) = some b)
    (k : ∀ a, f a = some b → g a = some b) : (x >>= g) = some b := by
  obtain ⟨a,oa,hit⟩ := Option.bind_eq_some_iff.mp h
  exact Option.bind_eq_some_iff.mpr ⟨a,oa,k a hit⟩

attribute [local irreducible] actionSource actionVariant parse pathNameSource sourceReady typedReadSource
set_option maxHeartbeats 700000 in
theorem licensedVariant_prior (h : licensedBuild force prod src text dest files = some out) :
    licensedVariant force prod src text dest files = some out := by
  unfold licensedBuild at h
  unfold licensedVariant
  iterate 2 (apply optKeep h; rintro ⟨x,known⟩ h)
  apply optKeep h
  rintro ⟨x,known⟩ h
  cases x with
  | none => cases h
  | some roles =>
    obtain ⟨a,act,rest⟩ := Option.bind_eq_some_iff.mp h
    apply Option.bind_eq_some_iff.mpr
    refine ⟨a,?_,rest⟩
    have toOK {α : Type} {x : Except String α} {v} (p : x.toOption = some v) : x = .ok v := by
      cases x <;> cases p <;> rfl
    rw [actionVariant_prior (toOK act)]
    rfl
end CacheFitImage.TwoMode
#print axioms CacheFitImage.TwoMode.licensedVariant_prior
