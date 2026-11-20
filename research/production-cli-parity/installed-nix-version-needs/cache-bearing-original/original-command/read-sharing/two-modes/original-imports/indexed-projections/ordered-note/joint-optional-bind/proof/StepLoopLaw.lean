import VersionStepLaw
open Patchelf.Elf ClassView StoredNeeded MappedRequirements MappedPathSet
namespace CacheFitImage

private theorem sourceLoop_prior {step : α → β → Except String (ForInStep β)}
    {old new : (x : α) → (s : β) → Except String {b // step x s = .ok (.yield b)}}
    (keeps : ∀ x s out, old x s = .ok out → new x s = .ok out) (xs : List α) (s : β) {out : {last // forIn xs s step = .ok last}}
    (h : CacheRoles.sourceLoop step old xs s = .ok out) : CacheRoles.sourceLoop step new xs s = .ok out := by
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih =>
    rw [CacheRoles.sourceLoop] at h ⊢
    cases first : old x s with
    | error _ => simp [first,bind,Except.bind] at h
    | ok val =>
      rcases val with ⟨b,read⟩
      simp only [first,keeps _ _ _ first,bind,Except.bind] at h ⊢
      cases rest : CacheRoles.sourceLoop step old xs b with
      | error _ => simp [rest] at h
      | ok next =>
        obtain ⟨c,seen⟩ := next
        simp only [rest,pure,Except.pure,Except.ok.injEq] at h
        subst out
        rw [ih b rest]
        rfl

def worldFromNew (src : ByteArray) (ws : Words) (v : View) (w : Nat × List PathNameRole) (acc : List Span) :
    Except String {next // stepWorld (rawStep (emit src ws) v) w acc=.ok (.yield next)} := do
  let ⟨next,h⟩ ← CacheRoles.sourceLoop _ (stepFromNew src ws v) w.2 acc
  return ⟨next,by simp only [stepWorld,h,bind,Except.bind,pure,Except.pure]⟩

theorem worldFrom_prior (h : worldFrom src ws v w acc = .ok out) : worldFromNew src ws v w acc = .ok out := by
  unfold worldFrom at h
  unfold worldFromNew
  cases old : CacheRoles.sourceLoop _ (stepFrom src ws v) w.2 acc with
  | error _ => simp [old,bind,Except.bind] at h
  | ok next =>
    rw [sourceLoop_prior (new:=stepFromNew src ws v) (fun _ _ _ => stepFrom_prior) _ _ old]
    simpa only [old] using h

def versionSpansNew (src : ByteArray) (ws : Words) (t : PathNameSource) (initial : List (List (List Span)))
    (h : PathVersionNeeds.sectionsWith versionNameSpans (emit src ws) t.view=.ok initial) :
    Except String {reads // versionResources (emit src ws) t=.ok reads} := do
  let ⟨reads,eqn⟩ ← CacheRoles.sourceLoop _ (worldFromNew src ws t.view) t.worlds initial.flatten.flatten
  return ⟨reads,by rw [versionSteps,h]; exact eqn⟩

theorem versionSpans_prior (cert : versionSpans src ws t initial seen = .ok out) :
    versionSpansNew src ws t initial seen = .ok out := by
  unfold versionSpans at cert
  unfold versionSpansNew
  cases old : CacheRoles.sourceLoop _ (worldFrom src ws t.view) t.worlds initial.flatten.flatten with
  | error _ => simp [old,bind,Except.bind] at cert
  | ok next =>
    rw [sourceLoop_prior (new:=worldFromNew src ws t.view) (fun _ _ _ => worldFrom_prior) _ _ old]
    simpa only [old] using cert
end CacheFitImage
#print axioms CacheFitImage.versionSpans_prior
