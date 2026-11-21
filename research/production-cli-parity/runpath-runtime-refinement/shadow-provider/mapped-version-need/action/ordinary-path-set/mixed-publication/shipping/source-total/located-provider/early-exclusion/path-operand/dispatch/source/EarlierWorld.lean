import EarlyNames
import FitWords
import Winner
open Patchelf.Elf ClassView StoredNeeded MappedRequirements NeededReplacement ClassView.NeededRoleRows VersionWord.Joint
namespace EarlierSource
private theorem priority {P : ByteArray → Prop} (original : elect src = .ok (some s)) (source : interpret src = .ok obs)
    (cache : (noRuntimeCache src.size).run src = .ok ((),spans))
    (pair : effectivePairs ps s.dependencies = [(old,name)])
    (nom : ∀ dst, nominal src ps s = .ok dst → P dst)
    (fit : ∀ e dst, Mixed.fittingOne src ps page s e (obs.1.map (action ps),obs.2) = .ok dst → P dst)
    (later : replaceStoredOccurrences src ps s obs = .ok proposed) (done : P proposed) :
    ∃ out, foreignReplaceWithSpelling src ps page = .ok out ∧ P out := by
  cases first : nominal src ps s with
  | ok dst =>
    refine ⟨dst,?_,nom dst first⟩
    unfold foreignReplaceWithSpelling foreignWith
    rw [original,okBind]
    unfold nominal at first
    rw [first]; rfl
  | error why =>
    unfold foreignReplaceWithSpelling foreignWith
    rw [original,okBind]
    unfold nominal at first
    rw [first]
    dsimp only
    rw [cache,okBind,source,okBind]
    cases selected : Mixed.fittingOne src ps page s why (obs.1.map (action ps),obs.2) with
    | ok out =>
      refine ⟨out,?_,fit _ _ selected⟩
      unfold Mixed.fittingOne at selected
      simp only [pair] at selected ⊢
      rw [selected]; rfl
    | error e =>
      refine ⟨proposed,?_,done⟩
      unfold Mixed.fittingOne at selected
      simp only [pair] at selected ⊢
      rw [selected]; cases obs
      simp [later,pure,Except.pure,Except.mapError]

private def fitSurface (src path old name : ByteArray) (page : Nat) (o : Owner src) :
    Except String (PLift (∀ b out, replaceSlot src name false page (some old) = .ok b →
      finishWith src b (some o.source) [(old,name)] = .ok out → Surface src out path [(old,name)])) := do
  match state : fittedSource src name false page (some old) with
  | .error e =>
    return ⟨fun _ _ h => by rw [replaceSlot_stage,state] at h; cases h⟩
  | .ok _ =>
    let fit ← fitWords src old name page
    let ⟨safe⟩ ← finishNames src path [(old,name)] o fit.val
    return ⟨fun _ _ h => (fit.property _ h).symm ▸ safe _⟩

def Winner (src path old name : ByteArray) (page : Nat) : Prop :=
  let ps := [(old,name)]
  ∃ dst s obs, elect src = .ok (some s) ∧ interpret src = .ok obs ∧ effectivePairs ps s.dependencies = ps ∧
    foreignReplaceWithSpelling src ps page = .ok dst ∧ Surface src dst path ps

def winner (src path old name : ByteArray) (page : Nat) : Except String (PLift (Winner src path old name page)) := do
  let ps := [(old,name)]
  let o ← owner src
  let ⟨ws,plan⟩ ← record (occurrencePlan src ps o.source)
  let ⟨valid⟩ ← needProof (Licensed src ws []) "unlicensed occurrence assignment"
  let t ← MixedStorage.whole src ws o valid
  let ⟨effect⟩ ← nominalEffect src ws ps valid
  let ⟨n,before,after⟩ ← NoteSelectors.checked src ws
  let ⟨ok⟩ ← needProof (effectivePairs ps o.source.dependencies = ps ∧
    (o.source.meaning ps == t.target.meaning []) = true ∧ o.source.view.linuxI386 src = true)
    "original occurrence projections do not realize this replacement"
  let ⟨permitted⟩ ← whenChecked src path ps o ws t
  let nom ← storedPlan src ps
  let ⟨nSafe⟩ ← finishNames src path ps o nom.val
  let ⟨fSafe⟩ ← fitSurface src path old name page o
  return ⟨by
    obtain ⟨l,v,source,target⟩ := effect
    have ck : checkElected (some o.source) (emit src ws) ps = .ok () := by
      simp [checkElected,t.elected,ok.2.1,need,bind,Except.bind,pure,Except.pure]
    have op : retainForeignOperands src (emit src ws) = .ok () := by
      by_cases same : (src == emit src ws) = true
      · simp [retainForeignOperands,same,pure,Except.pure]
      · simp [retainForeignOperands,same,o.header,ok.2.2,t.retained,before,after,bind,Except.bind,pure,Except.pure]
    have joint : replaceStoredOccurrences src ps o.source (l,v) = .ok (emit src ws) := by
      simp [replaceStoredOccurrences,plan,checkObservation,target,finishWith,ck,op,bind,Except.bind,pure,Except.pure]
    have done := permitted ck
    obtain ⟨sp,cache,_⟩ := done.2.1
    obtain ⟨dst,run,rights⟩ := priority (page:=page) (P:=fun d => Surface src d path ps) o.elected source cache ok.1
      (fun out h => by
        unfold nominal at h
        rw [nom.property,okBind] at h
        obtain ⟨_,_,h⟩ := getBind h
        exact nSafe _ h)
      (fun e out h => by
        unfold Mixed.fittingOne at h
        rw [ok.1] at h
        obtain ⟨x,initial,h⟩ := getBind h
        obtain ⟨_,_,h⟩ := getBind h
        obtain ⟨y,endFit,h⟩ := getBind h
        obtain ⟨_,_,h⟩ := getBind h
        cases h
        exact fSafe _ _ initial endFit)
      joint done
    exact ⟨dst,o.source,_,o.elected,source,ok.1,run,rights⟩⟩
end EarlierSource
#print axioms EarlierSource.winner
