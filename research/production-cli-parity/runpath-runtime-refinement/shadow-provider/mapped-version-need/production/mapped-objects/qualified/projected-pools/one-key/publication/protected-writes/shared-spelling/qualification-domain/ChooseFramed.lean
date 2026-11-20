import PrioritySpelling
namespace Patchelf.Elf.NeededReplacement
open ClassView StoredNeeded MappedRequirements
open VersionWord.Joint
theorem choose_framed {src old text : ByteArray} {r : Source} {obs : Observation} {page : Nat}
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
    (free : roleNotesCacheFree n = true)
    {P : ByteArray → Prop}
    (fromNominal : ∀b, nominal src [(old,text)] r = .ok b → P b)
    (fromFit : ∀reason b, fittingOne src [(old,text)] page r reason (obs.1.map (action [(old,text)]),obs.2) = .ok b → P b)
    (fromOccurrence : ∀b, replaceStoredOccurrences src [(old,text)] r obs = .ok b → P b)
    (last : P out) :
    ∃ dst, foreignReplaceWithSpelling src [(old,text)] page = .ok dst ∧
      P dst := by
  let pairs := [(old,text)]
  let want := (obs.1.map (action pairs),obs.2)
  cases first : nominal src pairs r with
  | ok dst =>
    refine ⟨dst,?_,fromNominal _ first⟩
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
      refine ⟨x,?_,fromFit _ _ fit⟩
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
          refine ⟨x,?_,fromOccurrence _ earlier⟩
          simp only [pure,Except.pure,Except.mapError]
        | error err =>
          refine ⟨out,?_,last⟩
          have check : checkObservation true (owners.map (action [(old,text)]),versions) out = .ok () := by
            simp [checkObservation,accepted.2.1,Bind.bind,Except.bind,pure,Except.pure]
          simp only [originalSpelling,one,mat,okBind,spell,check,accepted.1,accepted.2.2,notes,free,need,
            if_true,pure,Except.pure,Except.mapError]
end Patchelf.Elf.NeededReplacement
#print axioms Patchelf.Elf.NeededReplacement.choose_framed
