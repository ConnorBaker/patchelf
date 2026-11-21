import Historical
namespace Patchelf.Elf.NeededReplacement.RetryComparison
open ClassView StoredNeeded MappedRequirements

def diagnostic := "mixed edit changes mapped version, object or symbol"

def kept (s t : Source) (pairs : List Names) : Bool :=
  s.objectData == t.objectData &&
    rolesMeaning s.view.format s.roles pairs == rolesMeaning t.view.format t.roles []

def finish (src text : ByteArray) (pairs : List Names) (out : ByteArray) : Except String ByteArray := do
  let (owners,versions) ← interpret src
  checkObservation true (owners.map (action pairs),versions) out
  checkPathStringRoles src out (some (29,text)) pairs pathStringTag
  retainForeignOperands src out
  need (roleNotesCacheFree (← roleNotes src)) "cached mixed edit"
  return out

def retry (src text : ByteArray) (pairs : List Names) (s : Source) : Option ByteArray := do
  let ws ← (mixedPathPlan src text pairs s true).toOption
  let alternative := emit src ws
  let fresh ← (elect alternative).toOption.join
  guard (kept s fresh pairs)
  (finish src text pairs alternative).toOption

def withFirstDraft (src text : ByteArray) (pairs : List Names)
    (next : Source → ByteArray → Source → Except String ByteArray) : Except String ByteArray := do
  let some s ← elect src | throw "missing original mapped roles"
  let ws ← mixedPathPlan src text pairs s
  let out := emit src ws
  let some t ← elect out | throw "missing final mapped roles"
  next s out t

def first (src text : ByteArray) (pairs : List Names) (s : Source) (out : ByteArray) (t : Source) : Except String ByteArray := do
  need (kept s t pairs) diagnostic
  finish src text pairs out

def second (src text : ByteArray) (pairs : List Names) (s : Source) (out : ByteArray) (t : Source) : Except String ByteArray := do
  if kept s t pairs then return ← finish src text pairs out
  if s.roles.any (·.symbols.version.isSome) then
    if let some accepted := retry src text pairs s then return accepted
  throw diagnostic

set_option maxRecDepth 8192 in
theorem original (src text pairs) : Historical.mixedPathSpelling src text pairs =
    withFirstDraft src text pairs (first src text pairs) := rfl

theorem candidate (src text pairs) : mixedPathSpelling src text pairs =
    withFirstDraft src text pairs (second src text pairs) := rfl

def Admitted (src text : ByteArray) (pairs : List Names) (out : ByteArray) : Prop :=
  ∃ s ws t, elect src = .ok (some s) ∧ mixedPathPlan src text pairs s false = .ok ws ∧
    elect (emit src ws) = .ok (some t) ∧ kept s t pairs = false ∧
    s.roles.any (·.symbols.version.isSome) = true ∧ retry src text pairs s = some out

private theorem firstOrRetry (src text pairs s ws t)
    (hs : elect src = .ok (some s)) (hp : mixedPathPlan src text pairs s false = .ok ws)
    (ht : elect (emit src ws) = .ok (some t)) : let out := emit src ws
    second src text pairs s out t = first src text pairs s out t ∨
    ∃ b, first src text pairs s out t = .error diagnostic ∧
      second src text pairs s out t = .ok b ∧ Admitted src text pairs b := by
  dsimp only
  cases hk : kept s t pairs with
  | true =>
    left
    simp only [second,first,hk,if_true,need]
    cases finish src text pairs (emit src ws) <;> rfl
  | false =>
    cases hv : s.roles.any (·.symbols.version.isSome) with
    | false =>
      left
      simp only [first,second,need,hk,hv,Bool.false_eq_true,if_false]
      rfl
    | true =>
      cases hr : retry src text pairs s with
      | none =>
        left
        simp only [first,second,need,hk,hv,hr,Bool.false_eq_true,if_true,if_false]
        rfl
      | some b =>
        right
        refine ⟨b,?_,?_,s,ws,t,hs,hp,ht,hk,hv,hr⟩
        · simp only [first,need,hk,Bool.false_eq_true,if_false]; rfl
        · simp only [second,hk,hv,hr,Bool.false_eq_true,if_true,if_false]; rfl

attribute [local irreducible] elect mixedPathPlan emit first second

theorem exactChange (src text pairs) :
    mixedPathSpelling src text pairs = Historical.mixedPathSpelling src text pairs ∨
    ∃ b, Historical.mixedPathSpelling src text pairs = .error diagnostic ∧
      mixedPathSpelling src text pairs = .ok b ∧ Admitted src text pairs b := by
  rw [original,candidate]
  unfold withFirstDraft
  cases hs : elect src with
  | error e => exact Or.inl rfl
  | ok v =>
    simp only [bind,Except.bind] 
    cases v with
    | none => exact Or.inl rfl
    | some s =>
      dsimp only
      cases hp : mixedPathPlan src text pairs s false with
      | error e => exact Or.inl rfl
      | ok ws =>
        dsimp only
        cases ht : elect (emit src ws) with
        | error e => exact Or.inl rfl
        | ok w =>
          dsimp only
          cases w with
          | none => exact Or.inl rfl
          | some t => exact firstOrRetry src text pairs s ws t hs hp ht
/-- All original command results that produced bytes still produce those exact bytes. -/
theorem success (h : Historical.mixedPathSpelling src text pairs = .ok out) :
    mixedPathSpelling src text pairs = .ok out := by
  rcases exactChange src text pairs with same | ⟨_,old,_,_⟩
  · exact same.trans h
  · rw [h] at old
    contradiction

/-- Even a diagnostic with the same text from an earlier phase is preserved
    unless this actual first draft fails retention and a checked retry succeeds. -/
theorem outside (h : ∀ b, ¬Admitted src text pairs b) :
    mixedPathSpelling src text pairs = Historical.mixedPathSpelling src text pairs := by
  rcases exactChange src text pairs with same | ⟨b,_,_,accepted⟩
  · exact same
  · exact False.elim (h b accepted)

theorem diagnosticPreserved (h : Historical.mixedPathSpelling src text pairs = .error reason)
    (different : reason ≠ diagnostic) : mixedPathSpelling src text pairs = .error reason := by
  rcases exactChange src text pairs with same | ⟨_,old,_,_⟩
  · exact same.trans h
  · exact False.elim (different (Except.error.inj (h.symm.trans old)))

theorem admitted {src text pairs out} (w : Admitted src text pairs out) :
    Historical.mixedPathSpelling src text pairs = .error diagnostic ∧
    mixedPathSpelling src text pairs = .ok out := by
  obtain ⟨s,ws,t,hs,hp,ht,hk,hv,hr⟩ := w
  rw [original,candidate]
  simp only [withFirstDraft,hs,hp,ht,bind,Except.bind]
  constructor
  · simp only [first,need,hk,Bool.false_eq_true,if_false]; rfl
  · simp only [second,hk,hv,hr,Bool.false_eq_true,if_true,if_false]; rfl

#print axioms exactChange
#print axioms success
#print axioms diagnosticPreserved
#print axioms admitted
end Patchelf.Elf.NeededReplacement.RetryComparison
