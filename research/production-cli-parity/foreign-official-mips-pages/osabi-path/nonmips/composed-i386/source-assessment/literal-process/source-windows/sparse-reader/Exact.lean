import Baseline
open Patchelf Elf ClassView StoredNeeded
namespace Audit
def concrete (q : Q α) : Baseline.Q α where
  run src := q.readWith (·.bytes src)
  replay h frame := q.replayWith h frame
@[simp] theorem conc_give (a : α) : concrete (give a) = Baseline.give a := rfl
@[simp] theorem conc_fail (msg : String) : concrete (fail (α:=α) msg) = Baseline.fail msg := rfl
@[simp] theorem conc_pure (a : α) : concrete (pure a) = (pure a : Baseline.Q α) := rfl
@[simp] theorem conc_bind (q : Q α) (k : α → Q β) :
  concrete (q >>= k) = concrete q >>= (fun a => concrete (k a)) := rfl
@[simp] theorem conc_fetch (s : Span) : concrete (fetch s) = Baseline.fetch s := rfl
@[simp] theorem conc_lift (e : Except String α) : concrete (liftE e) = Baseline.liftE e := by cases e <;> rfl
@[simp] theorem conc_guard (b : Bool) (msg : String) : concrete (guardQ b msg) = Baseline.guardQ b msg :=
  conc_lift _
@[simp] theorem conc_tables (n : Nat) : concrete (tables n) = Baseline.tables n := by
  simp [tables, Baseline.tables]
@[simp] theorem conc_loop (xs : List α) (init : β) (step : α → β → Q (ForInStep β)) :
    concrete (forIn xs init step) = forIn xs init (fun a b => concrete (step a b)) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons,conc_bind]
    congr 1
    funext result
    cases result <;> simp only [conc_pure,ih]
theorem cache_eq (n : Nat) : concrete (noRuntimeCache n) = Baseline.noRuntimeCache n := by
  simp only [noRuntimeCache,Baseline.noRuntimeCache,conc_bind,conc_tables]
  congr 1
  funext a
  dsimp only
  cases h : a.1.sections[a.1.names]? <;> simp
end Audit
#print axioms Audit.cache_eq
