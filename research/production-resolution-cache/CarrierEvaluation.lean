import Editor.ResolutionView

namespace CarrierEvaluation
open Editor Editor.Header Editor.ResolutionNote Acquisition

abbrev eval (src : ByteArray) (x : Reading α) := x.run.run src

theorem eval_bind (src : ByteArray) (x : Reading α) (k : α → Reading β) :
    eval src (x >>= k) = eval src x >>= fun a => eval src (k a) := by
  change Query.run src (Query.bind x.run _) = _
  rw [Query.run_bind]
  unfold eval
  cases x.run.run (View.source src) <;> rfl

theorem eval_mapM (src : ByteArray) (xs : List α) (f : α → Reading β) :
    eval src (xs.mapM f) = xs.mapM (fun x => eval src (f x)) := by
  suffices ∀ ys acc, eval src (List.mapM.loop f ys acc) =
      List.mapM.loop (fun x => eval src (f x)) ys acc from this xs []
  intro ys
  induction ys with
  | nil => intro acc; rfl
  | cons y ys ih =>
    intro acc
    simp only [List.mapM.loop,eval_bind,ih]

theorem eval_pure (src : ByteArray) (x : α) : eval src (pure x) = .ok x := rfl
theorem eval_fetch (src : ByteArray) (a : Area) : eval src (fetch a) = .ok (a.bytes src) := rfl
theorem eval_optional (src : ByteArray) (a : Option Area) :
    eval src (a.mapM fetch) = .ok (a.map (·.bytes src)) := by cases a <;> rfl

end CarrierEvaluation
