import Init.Data.Array.Monadic
import Init.Data.Range.Lemmas

def StepState (k : α → β) : ForInStep α → ForInStep β
  | .done s => .done (k s)
  | .yield s => .yield (k s)

/-- Transport the accumulator while retaining original traversal and failures. -/
theorem loopState [Monad m] [LawfulMonad m] (xs : List α) (k : β → γ)
    (a : α → β → m (ForInStep β)) (b : α → γ → m (ForInStep γ))
    (step : ∀ x s, b x (k s) = StepState k <$> a x s) (s : β) :
    forIn xs (k s) b = k <$> forIn xs s a := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.forIn_cons,step,bind_map_left, map_bind]
    congr 1
    funext y
    cases y <;> simp [StepState,ih]

theorem rangeWords [Monad m] [LawfulMonad m] (range : Std.Legacy.Range) (read : Nat → m α)
    (make : Nat → α → β) (xs suffix : List β) :
    forIn range (xs++suffix) (fun i s => (fun x => ForInStep.yield (make i x :: s)) <$> read i) =
    (·++suffix) <$> forIn range xs (fun i s => (fun x => ForInStep.yield (make i x :: s)) <$> read i) := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  apply loopState (k := (· ++ suffix))
  intro _ _
  simp [Functor.map_map,StepState]

theorem pushRows [Monad m] [LawfulMonad m] (es : List α) (mk : α → β) (acc : List β) :
    forIn es acc (fun r s => (pure (.yield (mk r :: s)) : m _)) = pure ((es.map mk).reverse ++ acc) := by
  induction es generalizing acc with
  | nil => simp
  | cons e es ih => simp only [List.forIn_cons,pure_bind,ih,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
