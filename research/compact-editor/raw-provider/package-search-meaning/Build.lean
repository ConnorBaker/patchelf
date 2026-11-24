import Actual
open Editor PackageSearch

namespace PackageSearch.Search
instance : LawfulMonad Search := LawfulMonad.mk' Search
  (by
    intro α x
    change x.bind Search.done = x
    induction x with
    | done => rfl
    | ask q k ih => exact congrArg (Search.ask q) (funext ih))
  (fun _ _ => rfl)
  (by
    intro α β γ x f g
    induction x with
    | done => rfl
    | ask q k ih => exact congrArg (Search.ask q) (funext ih))

@[simp] theorem run_map {m : Type → Type} [Monad m] [LawfulMonad m] (h : Request → m Bool)
    (f : α → β) (x : Search α) : (f <$> x).run h = f <$> (x.run h) := by
  simp only [← bind_pure_comp,run_bind,run_pure]

theorem build_actual {m : Type → Type} [Monad m] [LawfulMonad m] (h : Request → m Bool)
    (names : List (Nat × ByteArray)) (debug : Bool) :
    (build names debug).run h = ResolutionSearch.resolve (fun d => h (.deferred d))
      (fun f => h (.readable f)) names (if debug then some (fun b => h (.trace b) >>= fun _ => pure ()) else none) := by
  unfold build ResolutionSearch.resolve
  dsimp only
  split
  · rfl
  · simp only [run_bind,run_for]
    congr 1
    · congr 1
      funext d cache
      simp only [Function.comp_apply,run_question]
      apply bind_congr
      intro deferred
      try simp only [run_for]
      congr 1
      · congr 1
        funext file cache
        cases deferred <;> simp only [Bool.false_eq_true,ite_false,ite_true,
          run_bind,run_question,run_pure,pure_bind]
        apply bind_congr; intro readable; cases readable <;> simp
    · funext cache
      split
      · rfl
      · simp only [run_bind,Std.TreeMap.foldlM_eq_foldlM_toList,run_fold,run_pure]
        congr 1
        · congr 1
          funext acc data
          cases debug <;> simp
end PackageSearch.Search
