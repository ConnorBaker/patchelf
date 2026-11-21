import Patchelf.Elf.MappedVersym
import Init.Data.Range.Lemmas
open Patchelf.Elf StoredNeeded ClassView
namespace ReadProjection
set_option linter.unusedSimpArgs false
def eval (src : ByteArray) (q : Q α) := (q.run src).map Prod.fst
@[simp] theorem eval_pure (src) (x : α) : eval src (pure x) = .ok x := rfl
@[simp] theorem eval_bind (src) (a : Q α) (k : α → Q β) :
    eval src (a >>= k) = (eval src a >>= fun x => eval src (k x)) := by
  unfold eval
  change ((thenQ a k).run src).map _ = _
  simp only [thenQ]
  cases h : a.run src with
  | error e => rfl
  | ok p => cases p with | mk x ss =>
    cases hk : (k x).run src with
    | error e => simp [h,hk,bind,Except.bind,Except.map,Functor.map]
    | ok p => cases p; simp [h,hk,bind,Except.bind,Except.map,Functor.map,pure,Except.pure]
@[simp] theorem eval_lift (s) (a : Except String α) : eval s (liftE a) = a := by cases a <;> rfl
@[simp] theorem eval_guard (s) (b) (e) : eval s (guardQ b e) = need b e := eval_lift .. 
@[simp] theorem eval_fail (s) (why) : eval s (fail why : Q α) = .error why := rfl
theorem eval_list (s) (l : List α) (z : β) (k : α → β → Q (ForInStep β)) :
    eval s (forIn l z k) = forIn l z (fun x b => eval s (k x b)) := by
  induction l generalizing z with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons,List.forIn_cons,eval_bind]
    cases h : eval s (k x z) with
    | error e => rfl
    | ok next => cases next with
      | done b => rfl
      | yield b => exact ih b
@[simp] theorem eval_range (s) (l : Std.Legacy.Range) (z : β) (k : Nat → β → Q (ForInStep β)) :
    eval s (forIn l z k) = forIn l z (fun x b => eval s (k x b)) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.forIn_eq_forIn_range',eval_list]
end ReadProjection
