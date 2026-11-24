import SearchPlan
import Batteries.Lean.LawfulMonad
import Std.Data.TreeMap.Lemmas
open Editor PackageSearch
variable {m : Type → Type} [Monad m] [LawfulMonad m] (h : Request → m Bool)
namespace PackageSearch.Search

omit [LawfulMonad m] in
@[simp] theorem run_pure (a : α) : (pure a : Search α).run h = pure a := rfl

@[simp] theorem run_bind (x : Search α) (f : α → Search β) :
    (x >>= f).run h = x.run h >>= fun a => (f a).run h := by
  induction x with
  | done => simp [Bind.bind,bind,run]
  | ask q k ih =>
    change (h q >>= fun b => ((k b).bind f).run h) = (h q >>= fun b => (k b).run h) >>= _
    rw [bind_assoc]
    exact bind_congr ih

@[simp] theorem run_for {f : α → β → Search (ForInStep β)} (xs : List α) (a : β) :
    (forIn xs a f).run h = forIn xs a (fun x s => (f x s).run h) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons,List.forIn_cons,run_bind]
    apply bind_congr
    intro step
    cases step <;> first | apply ih | rfl

@[simp] theorem run_filter (f : α → Search Bool) (xs : List α) :
    (xs.filterM f).run h = xs.filterM (fun a => (f a).run h) := by
  have aux {xs : List α} (acc : List α) : (List.filterAuxM f xs acc).run h =
      List.filterAuxM (fun a => (f a).run h) xs acc := by
    induction xs generalizing acc with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filterAuxM,run_bind]
      apply bind_congr
      intro b
      exact ih _
  simp only [List.filterM, run_bind, aux, run_pure]

@[simp] theorem run_fold (f : α → β → Search α) (xs : List β) (a : α) :
    (xs.foldlM f a).run h = xs.foldlM (fun s x => (f s x).run h) a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp [List.foldlM,ih]

@[simp] theorem run_question (q : Request) : (question q).run h = h q := by simp [question, run]
omit [LawfulMonad m] in
@[simp] theorem run_report (b : ByteArray) : (report b).run h = (h (.trace b) >>= fun _ => pure ()) := rfl

theorem shrink_actual (path : ByteArray) (ns prefixes : List ByteArray) (debug : Bool) :
    (PackageSearch.shrink path ns prefixes debug).run h = SearchPath.shrink (fun p => h (.eligible p)) path ns prefixes
      (if debug then some (fun b => h (.trace b) >>= fun _ => pure ()) else none) := by
  unfold PackageSearch.shrink SearchPath.shrink SearchPath.shrinkDirs
  simp only [run_bind,run_for]
  congr 1
  · congr 1
    funext d s
    try dsimp only
    cases debug <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    all_goals repeat' first | split | apply bind_congr | intro
    all_goals simp [run_bind,run_filter,apply_ite]
  · funext s
    try dsimp only
    cases h₁ : prefixes.isEmpty <;> cases h₂ : (s.2.size == 1 && s.2[0]! == ByteArray.empty) <;> simp
end PackageSearch.Search
