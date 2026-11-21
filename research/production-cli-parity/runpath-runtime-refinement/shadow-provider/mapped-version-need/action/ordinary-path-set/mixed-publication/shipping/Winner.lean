import PrioritySelection
import BindingTarget
open Patchelf.Elf ClassView StoredNeeded MappedRequirements NeededReplacement
namespace Mixed
def fittingOne (src : ByteArray) (pairs : List Names) (page : Nat) (role : Source) (why : String) (want : Observation) := do
  let out ← match effectivePairs pairs role.dependencies with
    | [] => pure src
    | [(old,name)] => ClassView.replaceSlot src name false page (some old)
    | _ => throw why
  checkObservation true want out
  let realized ← finishWith src out (some role) pairs
  retainForeignOperands src realized
  return realized

theorem fittingOne_result (h : fittingOne src pairs page role why want = .ok out) :
    Accepts src out role pairs want := by
  let k := fun (cand : ByteArray) => do
    checkObservation true want cand
    let val ← finishWith src cand (some role) pairs
    retainForeignOperands src val
    return val
  have last (cand : ByteArray) (rest : k cand = .ok out) : Accepts src out role pairs want := by
    unfold k at rest
    obtain ⟨u,check,n⟩ := getBind rest
    cases u
    obtain ⟨value,fin,publish⟩ := getBind n
    obtain ⟨u,operands,eq⟩ := getBind publish
    cases u; cases eq
    have proof := finished_result (checked_observation check) fin
    exact ⟨proof.1,proof.2.1,operands⟩

  unfold fittingOne at h
  split at h <;> obtain ⟨cand,_,tail⟩ := getBind h <;> exact last cand tail


private theorem spelling_checked (h : originalSpelling src ps role obs = .ok out) :
    Accepts src out role ps (obs.1.map (action ps),obs.2) := by
  obtain ⟨owners,versions⟩ := obs
  unfold originalSpelling at h
  dsimp only at h
  split at h
  · obtain ⟨⟨ws,reads⟩,_,h⟩ := getBind h
    obtain ⟨b,_,h⟩ := getBind h
    obtain ⟨_,ob,h⟩ := getBind h
    obtain ⟨_,checked,h⟩ := getBind h
    obtain ⟨_,op,h⟩ := getBind h
    obtain ⟨_,_,h⟩ := getBind h
    obtain ⟨_,_,h⟩ := getBind h
    cases h
    exact ⟨checked,checked_observation ob,op⟩
  · contradiction

theorem winner_checked {s : Source} (before : elect b = .ok (some s))
    (rd : interpret b = .ok obs)
    (one : effectivePairs ps s.dependencies = [(old,text)])
    (win : foreignReplaceWithSpelling b ps page = .ok dst) :
    Accepts b dst s ps (obs.1.map (action ps),obs.2) := by
  unfold foreignReplaceWithSpelling foreignWith at win
  rw [before,okBind] at win
  cases nom : nominal b ps s with
  | ok x =>
    have a := nominal_result rd nom
    unfold nominal at nom
    rw [nom] at win
    cases win
    exact a
  | error why =>
    unfold nominal at nom
    rw [nom] at win
    obtain ⟨_,_,win⟩ := getBind win
    rw [rd,okBind] at win
    dsimp only at win
    cases fit : fittingOne b ps page s why (obs.1.map (action ps),obs.2) with
    | ok x =>
      have a := fittingOne_result fit
      unfold fittingOne at fit
      simp only [one] at fit win
      rw [fit] at win
      cases win
      exact a
    | error e =>
      unfold fittingOne at fit
      simp only [one] at fit win
      rw [fit] at win
      cases early : replaceStoredOccurrences b ps s obs with
      | ok x =>
        simp only [early,pure,Except.pure,Except.mapError,Except.ok.injEq] at win
        exact win ▸ joint_result early
      | error e' =>
        simp only [early] at win
        cases last : originalSpelling b ps s obs with
        | error e'' => simp [last,Except.mapError] at win
        | ok x =>
          simp [last,Except.mapError] at win
          exact win ▸ spelling_checked last
end Mixed
