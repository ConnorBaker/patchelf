import Patchelf.Elf.MixedPathSpelling
open Patchelf.Elf ClassView StoredNeeded MappedRequirements NeededReplacement
namespace ProviderSuccess
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

private theorem bind_ok {x : Except String α} {f : α → Except String β} {y : β} :
    (x >>= f) = .ok y ↔ ∃ a, x = .ok a ∧ f a = .ok y := by cases x <;> simp [bind, Except.bind]

theorem fallback {src out : ByteArray} {ps : List Names} {check : ByteArray → Except String Unit}
    (h : providerPathSpelling src none ps check = .ok out) : check out = .ok () := by
  unfold providerPathSpelling at h
  simp only [bind_ok] at h
  obtain ⟨os, _, h⟩ := h
  cases os with
  | none => contradiction
  | some s =>
    simp only [bind_ok] at h
    obtain ⟨ws, _, t, _, h⟩ := h
    cases t with
    | none => contradiction
    | some t =>
      dsimp only at h
      split at h
      · simp only [bind_ok, pure, Except.pure, Except.ok.injEq] at h
        obtain ⟨_, ⟨_, _, _, _, _, hc, _, _, _, _, _, _, rfl⟩, rfl⟩ := h
        exact hc
      · contradiction

/-- Every accepted dependency edit on an enrolled source reopens the ordered
    partial-name roles. The shortcut for unchanged bytes uses the original read. -/
theorem provider {src out : ByteArray} {ps : List Names} {page : Nat} {v : View} {before}
    (id32 : src[4]? = some 1) (little : src[5]? = some 1) (viewed : view src = .ok v)
    (pages : (v.i386Pages src).isSome = true) (roles : providerRows src v = .ok before)
    (accepted : checkedProvider src ps page = .ok out) :
    (do providerRows out (← view out)) = .ok (before.map (renameProviderRefs ps)) := by
  let check := fun out => do
    let after ← if out == src then pure before else providerRows out (← view out)
    need (after == before.map (renameProviderRefs ps)) "replacement changes retained dynamic strings"
  have checked : check out = .ok () := by
    unfold checkedProvider at accepted
    simp only [id32,little,viewed,pages,roles] at accepted
    change (match (do let x ← foreignReplaceWithSpelling src ps page; check x; pure x) with
      | .ok x => pure x | .error e => (providerPathSpelling src none ps check).mapError (fun _ => e)) =
      .ok out at accepted
    split at accepted
    next x h =>
      simp only [bind_ok, pure, Except.pure, Except.ok.injEq] at h
      obtain ⟨_, _, _, hx, rfl⟩ := h
      cases accepted
      exact hx
    next e _ =>
      cases h : providerPathSpelling src none ps check true with
      | error _ => simp [h, Except.mapError] at accepted
      | ok x =>
        simp [h, Except.mapError] at accepted
        subst out
        exact fallback h
  unfold check at checked
  by_cases same : out = src
  · subst out
    simp [viewed,roles,bind,Except.bind] 
    apply Classical.byContradiction
    intro h
    simp [need,h] at checked
  · simp only [beq_iff_eq, same, if_false, bind_ok] at checked
    obtain ⟨w, hw, a, ha, equal⟩ := checked
    simp [hw,ha,bind,Except.bind]
    apply Classical.byContradiction
    intro h
    simp [need,h] at equal
