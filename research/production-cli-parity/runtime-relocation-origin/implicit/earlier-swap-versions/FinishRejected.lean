import EarlierOne
namespace Patchelf.Elf.NeededReplacement
open ClassView StoredNeeded ClassView.NeededRoleRows
private theorem branch_refusal (sv : view src = .ok v) (os : v.linuxI386 src = true)
    (c : (noRuntimeCache src.size).run src = .ok ((),frame)) (i : interpret src = .ok (owners,aux))
    (n : originalNeededNames v src = .ok ns) (two : effectivePairs pairs ns = a::b::tail)
    (body : (do let x ← foreignStored src pairs; retainForeignOperands src x; finishForeign src x pairs) = .error reason)
    (page : Nat) : foreignReplace src pairs page = .error reason := by
  unfold foreignReplace
  rw [body]
  rw [sv]
  try dsimp only [Bind.bind,Except.bind,pure,Except.pure]
  rw [os]
  try dsimp only [↓reduceIte,Bind.bind,Except.bind,pure,Except.pure]
  rw [c]
  try dsimp only [Bind.bind,Except.bind]
  rw [i]
  try dsimp only [Bind.bind,Except.bind]
  rw [n]
  try dsimp only [Bind.bind,Except.bind]
  rw [two]
  rfl



theorem finishRejected (first : checkForeignNames src cand pairs = .error msg)
    (fix : MappedRequirements.repair src cand pairs = .ok fixed)
    (last : checkForeignNames src fixed pairs = .error finalMsg) : ∃ why, finishForeign src cand pairs = .error why := by
  unfold finishForeign
  rw [first,fix]
  dsimp only [Bind.bind,Except.bind]
  split
  · exact ⟨_,rfl⟩
  · cases h : interpret cand with
    | error e => exact ⟨_,rfl⟩
    | ok obs =>
      dsimp only [Bind.bind,Except.bind]
      cases ck : checkObservation true obs fixed with
      | error e => exact ⟨_,rfl⟩
      | ok u =>
        dsimp only [Bind.bind,Except.bind]
        cases ret : retainForeignOperands src fixed with
        | error e => exact ⟨_,rfl⟩
        | ok u => exact ⟨finalMsg,by rw [last]; rfl⟩

theorem storedRefusal (lit : foreignStored src pairs = .ok (emit src ws))
    (s : PhysicalOnly src ws pairs) (c : (noRuntimeCache src.size).run src = .ok ((),frame))
    (si : interpret src = .ok original)
    (two : effectivePairs pairs (s.names.flatMap fun rows => rows.toList.filterMap fun (t,n) =>
      if t == 1 then some n else none) = a::b::tail)
    (fails : ∃ why, finishForeign src (emit src ws) pairs = .error why)
    (page : Nat) : ∃ why, foreignReplace src pairs page = .error why := by
  cases original with | mk owners aux =>
    obtain ⟨why,refuses⟩ := fails
    have nr : originalNeededNames s.v src = .ok (s.names.flatMap fun rows => rows.toList.filterMap fun (t,n) => if t == 1 then some n else none) := by
      rw [originalNeededNames,s.source]; rfl
    cases ret : retainForeignOperands src (emit src ws) with
    | error e => exact ⟨e,branch_refusal s.world s.linux c si nr two (by simp only [lit,ret,Bind.bind,Except.bind]) page⟩
    | ok u => exact ⟨why,branch_refusal s.world s.linux c si nr two (by simp only [lit,ret,refuses,Bind.bind,Except.bind]) page⟩
end Patchelf.Elf.NeededReplacement
