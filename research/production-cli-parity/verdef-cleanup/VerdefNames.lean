import Patchelf.Elf.VersionDefinitions
import Init.Data.Range.Lemmas

namespace Patchelf.Research.VerdefPath
open Patchelf.Elf Patchelf.Elf.ClassView

private abbrev Replay (pre : Prop) (post : α → Prop) (old new : Except String α) : Prop :=
  ∀ v, old = .ok v → post v → pre ∧ new = .ok v

private def stepPost (good : σ → Prop) : ForInStep σ → Prop
  | .done s | .yield s => good s

private theorem listReplay (good : σ → Prop) (left right : Nat → σ → Except String (ForInStep σ))
    (step : ∀ i s, Replay (good s) (stepPost good) (left i s) (right i s))
    (items : List Nat) (s : σ) : Replay (good s) good (forIn items s left) (forIn items s right) := by
  induction items generalizing s with
  | nil =>
    intro v ok valid
    cases ok
    exact ⟨valid,rfl⟩
  | cons i tail ih =>
    intro v ok valid
    rw [List.forIn_cons] at ok ⊢
    cases first : left i s with
    | error e => simp [first,Bind.bind,Except.bind] at ok
    | ok st =>
      cases st with
      | done x =>
        have same : x = v := by simpa [first,Bind.bind,Except.bind,Pure.pure,Except.pure] using ok
        subst v
        obtain ⟨prior,next⟩ := step i s _ first valid
        exact ⟨prior,by simp [next,Bind.bind,Except.bind,Pure.pure,Except.pure]⟩
      | yield x =>
        have rest : forIn tail x left = .ok v := by simpa [first,Bind.bind,Except.bind] using ok
        obtain ⟨mid,fresh⟩ := ih x v rest valid
        obtain ⟨prior,next⟩ := step i s _ first mid
        exact ⟨prior,by simp [next,fresh,Bind.bind,Except.bind]⟩

private theorem rangeReplay (good : σ → Prop) (left right : Nat → σ → Except String (ForInStep σ))
    (step : ∀ i s, Replay (good s) (stepPost good) (left i s) (right i s))
    (n : Nat) (s : σ) :
    Replay (good s) good (forIn [:n] s left) (forIn [:n] s right) := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  exact listReplay good left right step _ s

private abbrev Names := Array (Nat × ByteArray)
private abbrev State := MProd Nat Names
private def AllHits (P : Nat × ByteArray → Prop) (names : Names) := ∀ x ∈ names, P x

private theorem sameBind (action : Except String Unit)
    (left right : Unit → Except String α)
    (rest : Replay pre post (left ()) (right ())) :
    Replay pre post (action >>= left) (action >>= right) := by
  cases action with
  | error e => intro v h; contradiction
  | ok u => cases u; exact rest

private theorem mapReplay (old new : Except String σ)
    (k : σ → Except String α) (body : Replay pre good old new)
    (finish : ∀ s, Replay (good s) post (k s) (k s)) :
    Replay pre post (old >>= k) (new >>= k) := by
  intro v h valid
  cases res : old with
  | error e => simp [res,Bind.bind,Except.bind] at h
  | ok s =>
    have hk : k s = .ok v := by simpa [res,Bind.bind,Except.bind] using h
    obtain ⟨prior,same⟩ := body s res (finish s v hk valid).1
    exact ⟨prior,by simpa [same,Bind.bind,Except.bind] using hk⟩

private theorem returned (work : Except String Unit) (x : α)
    (hit : (do work; pure PUnit.unit; pure x : Except String α) = .ok y) : y = x := by
  cases work with
  | error => contradiction
  | ok u => cases u; cases hit; rfl

/-- Replay each actually consumed name lookup. The final array is the ordered trace of
    lookups, so it also covers repeated offsets and auxiliary parent names. -/
private theorem walk (Q : Names → Prop)
    (seen : definitionNames f bytes count old = .ok names) (final : Q names)
    (push : ∀ ns k v, old.lookup k = some v → Q (ns.push (k,v)) →
      Q ns ∧ newPool.lookup k = some v) :
    Q #[] ∧ definitionNames f bytes count newPool = .ok names := by
  let good (s : State) := Q s.snd
  suffices law : Replay (good ⟨0,#[]⟩) Q (definitionNames f bytes count old)
      (definitionNames f bytes count newPool) from law _ seen final
  unfold definitionNames
  apply sameBind
  apply mapReplay (good:=good)
  · apply rangeReplay good
    intro i s
    dsimp only
    apply sameBind
    apply sameBind
    apply sameBind
    apply mapReplay (good:=good)
    · apply rangeReplay good
      intro j t
      dsimp only
      apply sameBind
      cases lookup : old.lookup (f.read bytes t.fst 4) with
      | none => intro v failed; contradiction
      | some name =>
        intro v hit valid
        have result := returned _ _ hit
        subst v
        obtain ⟨before,newHit⟩ := push _ _ _ lookup valid
        refine ⟨before,?_⟩
        simpa only [newHit] using hit
    · rintro ⟨aux,values⟩ v hit valid
      cases hit
      exact ⟨valid,rfl⟩
  · rintro ⟨atDef,values⟩ v hit valid
    cases hit
    exact ⟨valid,rfl⟩

private theorem replay_hits (P : Nat × ByteArray → Prop)
    (seen : definitionNames f bytes count old = .ok names) (all : ∀ x ∈ names, P x)
    (preserve : ∀ k v, P (k,v) → old.lookup k = some v → newPool.lookup k = some v) :
    definitionNames f bytes count newPool = .ok names :=
  (walk (AllHits P) seen all fun _ k v lookup valid =>
    ⟨fun x h => valid x (Array.mem_push.mpr (Or.inl h)),
      preserve k v (valid _ (Array.mem_push_self ..)) lookup⟩).2

theorem definitionNames_source_hits (seen : definitionNames f bytes count pool = .ok names) :
    ∀ x ∈ names, pool.lookup x.1 = some x.2 := by
  let good := AllHits (fun x => pool.lookup x.1 = some x.2)
  change good names
  apply Classical.byContradiction
  intro bad
  have emptyBad := (walk (newPool:=pool) (fun ns => ¬good ns) seen bad (by
    intro ns k v lookup badPush
    refine ⟨fun prior => badPush (fun x member => ?_),lookup⟩
    rcases Array.mem_push.mp member with prev | rfl
    · exact prior _ prev
    · exact lookup)).1
  exact emptyBad (by simp [good,AllHits])

theorem definitionNames_transport (seen : definitionNames f bytes count old = .ok names)
    (same : ∀ x ∈ names, newPool.lookup x.1 = old.lookup x.1) :
    definitionNames f bytes count newPool = .ok names :=
  replay_hits (fun x => newPool.lookup x.1 = old.lookup x.1) seen same
    (fun _ _ eq hit => eq.trans hit)

theorem definitionNames_of_hits (seen : definitionNames f bytes count old = .ok names)
    (retained : ∀ x ∈ names, newPool.lookup x.1 = some x.2) :
    definitionNames f bytes count newPool = .ok names :=
  replay_hits (fun x => newPool.lookup x.1 = some x.2) seen retained (fun _ _ ok _ => ok)

end Patchelf.Research.VerdefPath
