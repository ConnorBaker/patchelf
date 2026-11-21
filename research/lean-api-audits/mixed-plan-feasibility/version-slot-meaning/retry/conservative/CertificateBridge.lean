import Retry
import Patchelf.Elf.PathRoleRequest
namespace Patchelf.Elf.NeededReplacement.RetryComparison
open ClassView StoredNeeded MappedRequirements

/-- The hypotheses used by the selected public certificate's certifiedResult.
    The original byte and publication witnesses keep the same output. -/
theorem certifiedResult (h : elect src = .ok (some s)) (w : mixedPathPlan src path names s = .ok ws)
    (dst : elect (emit src ws) = .ok (some t))
    (same : (s.objectData == t.objectData && rolesMeaning s.view.format s.roles names == rolesMeaning t.view.format t.roles []) = true)
    (effect : Effect src (emit src ws) names)
    (role : RoleRequest src (emit src ws) (some (29,path)) names pathStringTag)
    (ops : retainForeignOperands src (emit src ws) = .ok ())
    (before : roleNotes src = .ok note) (free : roleNotesCacheFree note = true) :
    mixedPathSpelling src path names = .ok (emit src ws) := by
  apply success
  obtain ⟨owners,vs,h1,h2⟩ := effect
  have nominal : checkObservation true (owners.map (action names),vs) (emit src ws) = .ok () := by
    simp [checkObservation,h2,bind,Except.bind,pure,Except.pure]
  have originalPlan := (Historical.originalPlan src path names s).trans w
  simp only [Historical.mixedPathSpelling,h,originalPlan,dst,same,need,if_true,h1,nominal,role.checked,
    ops,before,free,bind,Except.bind,pure,Except.pure]
#print axioms certifiedResult
end Patchelf.Elf.NeededReplacement.RetryComparison
