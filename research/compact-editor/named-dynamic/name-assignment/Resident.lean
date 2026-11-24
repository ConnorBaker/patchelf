import Page

open Editor
open private nameIndex from Editor.Dynamic

namespace StoredPath

/-- Each requested name already has its elected index in the original pool.
    The actual insertion traversal returns those operands in order and leaves the pool intact. -/
theorem residentRows (pool : ByteArray) (tag : Nat) (names : List ByteArray) (index : ByteArray → Nat)
    (clean : ∀ s ∈ names, 0 ∉ s.data) (stored : ∀ s ∈ names, elected pool s (index s)) :
    ((names.mapM fun s => do return (tag, ← nameIndex 0 s)).run pool) =
      .ok (names.map (fun s => (tag,index s)),pool) := by
  induction names with
  | nil => rfl
  | cons s ss ih =>
    have c := clean s (by simp)
    obtain ⟨same,chosen⟩ := resident (stored s (by simp)) c
    have next := ih (fun n h => clean n (by simp [h])) (fun n h => stored n (by simp [h]))
    simpa [nameIndex,StateT.run,StateT.bind,StateT.pure,List.mapM_cons,c,same,chosen,
      bind,Except.bind,pure,Except.pure,Except.map] using congrArg (fun action => action.map fun pair =>
        ((tag,index s)::pair.1,pair.2)) next

end StoredPath
