import PrioritySelection
import NominalSpellingEffect
import NoteByUse
namespace Patchelf.Elf.NeededReplacement
open ClassView StoredNeeded MappedRequirements
open VersionWord.Joint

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

/-- Every successful higher priority realization has already checked the
    requested role observations. The lower spelling constructor supplies
    existence when all those partial choices decline. -/
theorem choose_spelling {src old text : ByteArray} {r : Source} {obs : Observation} {page : Nat}
    (elected : elect src = .ok (some r))
    (original : interpret src = .ok obs)
    (cache : (noRuntimeCache src.size).run src = .ok ((),ss))
    (primary : effectivePairs [(old,text)] r.dependencies = [(old,text)])
    (one : effectivePairs [(old,text)] (r.dependencies ++ obs.1.flatMap (fun e => [e.2.1,e.2.2]) ++
      r.roles.flatMap (fun v => v.requirements.map (·.provider))) = [(old,text)])
    (mat : spellingMaterials src old text r = .ok (ws,reads))
    (spell : spellBytes src ws reads = .ok out)
    (accepted : Accepts src out r [(old,text)] (obs.1.map (action [(old,text)]),obs.2))
    (notes : roleNotes src = .ok n)
    (free : roleNotesCacheFree n = true) :
    ∃ dst, foreignReplaceWithSpelling src [(old,text)] page = .ok dst ∧
      Accepts src dst r [(old,text)] (obs.1.map (action [(old,text)]),obs.2) := by
  let pairs := [(old,text)]
  let want := (obs.1.map (action pairs),obs.2)
  cases first : nominal src pairs r with
  | ok dst =>
    refine ⟨dst,?_,nominal_result original first⟩
    unfold foreignReplaceWithSpelling foreignWith
    rw [elected,okBind]
    unfold nominal at first
    rw [first]; rfl
  | error why =>
    unfold foreignReplaceWithSpelling foreignWith
    rw [elected,okBind]
    unfold nominal at first
    rw [first]
    dsimp only
    rw [cache,okBind,original,okBind]
    cases fit : fittingOne src pairs page r why want with
    | ok x =>
      refine ⟨x,?_,fittingOne_result fit⟩
      dsimp only [fittingOne,pairs,want] at fit
      simp only [primary] at fit ⊢
      rw [fit]; rfl
    | error e =>
      dsimp only [fittingOne,pairs,want] at fit
      simp only [primary] at fit ⊢
      rw [fit]
      cases obs with | mk owners versions =>
        cases earlier : replaceStoredOccurrences src pairs r (owners,versions) with
        | ok x =>
          refine ⟨x,?_,joint_result earlier⟩
          simp only [pure,Except.pure,Except.mapError]
        | error err =>
          refine ⟨out,?_,accepted⟩
          have check : checkObservation true (owners.map (action [(old,text)]),versions) out = .ok () := by
            simp [checkObservation,accepted.2.1,Bind.bind,Except.bind,pure,Except.pure]
          simp only [one,mat,okBind,spell,check,accepted.1,accepted.2.2,notes,free,need,
            if_true,pure,Except.pure,Except.mapError]
end Patchelf.Elf.NeededReplacement
#print axioms Patchelf.Elf.NeededReplacement.choose_spelling
