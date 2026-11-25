import Init.Data.List.Monadic

namespace Finalizers

/-- Cells are actions that read a function pointer when the loader visits them. -/
def run [Monad m] (call : α → m PUnit) (cells : List (m α)) : m PUnit :=
  cells.reverse.forM (fun cell => cell >>= call)

theorem prepend [Monad m] [LawfulMonad m] (call : α → m PUnit)
    (cells : List (m α)) (legacy : m α) :
    run call (legacy :: cells) = (do run call cells; legacy >>= call) := by
  simp [run]

private def callNumber (number : Nat) : StateM Nat PUnit :=
  set (if number == 0 then 2 else number + 10)

-- A callback changes the state from which the final callback will be selected.
example : (run callNumber [get, pure 0]).run 1 = (PUnit.unit, 12) := rfl

-- Capturing the same number at the start elects a different final callback.
example : ((do
    let initial ← get
    run callNumber [pure initial, pure 0]) : StateM Nat PUnit).run 1 = (PUnit.unit, 11) := rfl

end Finalizers
