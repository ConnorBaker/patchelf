import Matched
import Batteries.Tactic.OpenPrivate
open Editor.Header Acquisition
open private Query.mk from Editor.AreaQuery

theorem stable_trace (q : Control.Query α) (s t : ByteArray)
    (h : ∀ a ∈ q.spans s, a.bytes t = a.bytes s) : q.spans t = q.spans s := by
  induction q with
  | done => rfl
  | bytes a k ih =>
    simp only [Control.Query.spans,h a List.mem_cons_self]
    exact congrArg (a :: ·) (ih _ fun b hb => h b (List.mem_cons_of_mem _ hb))

private def q : Query Unit := Query.mk (pure ()) (fun b => if b.isEmpty then [] else [⟨0,1⟩]) (by intros; rfl)
example : q.spans .empty ≠ q.spans (ByteArray.empty.push 1) := by
  intro h
  exact Nat.noConfusion (congrArg List.length h : 0 = 1)
