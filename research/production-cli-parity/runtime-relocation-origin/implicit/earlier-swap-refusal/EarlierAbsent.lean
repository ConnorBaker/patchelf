import AbsentRepair
namespace Patchelf.Elf.NeededReplacement
open ClassView StoredNeeded ClassView.NeededRoleRows

theorem emptyAfter (s : MappedResult v src ws ls p)
    (empty : (s.rows.filter (·.1 == 0x6ffffffe)).isEmpty = true)
    (nov : s.rows.any (·.1 == 0x6ffffff0) = false) :
    MappedRequirements.atRole v (emit src ws) ls p = .ok [] ∧
    MappedVersym.atRole v (emit src ws) ls p = .ok none := by
  constructor
  · simp [MappedRequirements.atRole,s.read,empty,Bind.bind,Except.bind,pure,Except.pure]
  · simp [MappedVersym.atRole,s.dynamic,nov,Bind.bind,Except.bind,pure,Except.pure]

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

theorem earlier_refuses (lit : foreignStored src pairs = .ok (emit src ws))
    (s : PhysicalOnly src ws pairs)
    (cache : (noRuntimeCache src.size).run src = .ok ((),frame))
    (seen : interpret src = .ok (owners,aux))
    (selected : effectivePairs pairs (s.names.flatMap fun rows => rows.toList.filterMap fun (t,n) =>
      if t == 1 then some n else none) = a::b::tail)
    (sn : roleNotes src = .ok ns)
    (gnu : MappedRequirements.roles s.v src = .ok [[],[]])
    (vs : MappedVersym.roles s.v src = .ok [none,none])
    (main : (s.main.rows.filter (·.1 == 0x6ffffffe)).isEmpty = true ∧ s.main.rows.any (·.1 == 0x6ffffff0) = false)
    (opened : (s.opened.rows.filter (·.1 == 0x6ffffffe)).isEmpty = true ∧ s.opened.rows.any (·.1 == 0x6ffffff0) = false)
    (page : Nat) : ∃ reason, foreignReplace src pairs page = .error reason := by
  have nr : originalNeededNames s.v src = .ok (s.names.flatMap fun rows => rows.toList.filterMap fun (t,n) => if t == 1 then some n else none) := by
    rw [originalNeededNames,s.source]; rfl
  have en := emptyAfter s.main main.1 main.2
  have eo := emptyAfter s.opened opened.1 opened.2
  cases ret : retainForeignOperands src (emit src ws) with
  | error msg =>
    exact ⟨msg,branch_refusal s.world s.linux cache seen nr selected
      (by simp only [lit,ret,Bind.bind,Except.bind]) page⟩
  | ok u =>
    cases u
    have fix := repair_absent s.world s.cv s.pages s.origins gnu en.1 eo.1 vs en.2 eo.2 sn
      (notes_when_retained s.world s.linux sn ret) pairs
    have identical : (emit src ws == emit src ws) = true := by cases emit src ws with | mk ar => exact BEq.refl ar
    have err : finishForeign src (emit src ws) pairs = .error "mapped dependency names differ after replacement" := by
      simp [finishForeign,s.refused,fix,identical,Bind.bind,Except.bind]
    exact ⟨"mapped dependency names differ after replacement",branch_refusal s.world s.linux cache seen nr selected
      (by simp only [lit,ret,err,Bind.bind,Except.bind]) page⟩

end Patchelf.Elf.NeededReplacement
