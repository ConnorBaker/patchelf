import Fragment
import Init.Data.Range.Lemmas
open Patchelf Elf ClassView
namespace ObjectBlocks

def visit [m : Membership α ρ] [ForIn' (Except String) ρ α m] (xs : ρ) (init : σ)
    (step : (x : α) → x ∈ xs → σ → Except String σ) : Except String σ :=
  forIn' xs init (fun x h a => ForInStep.yield <$> step x h a)

theorem visit_list (xs : List α) (a : σ) (f : σ → τ)
    (u : (x : α) → x ∈ xs → σ → Except String σ) (v : (x : α) → x ∈ xs → τ → Except String τ)
    (commutes : ∀ x h b, f <$> u x h b = v x h (f b)) :
    f <$> visit xs a u = visit xs (f a) v := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [visit,List.forIn'_cons]
    have first := commutes x List.mem_cons_self a
    cases hu : u x List.mem_cons_self a with
    | error e => simp [hu] at first; simp [←first]; rfl
    | ok b =>
      simp [hu] at first
      simp only [←first]
      exact ih b _ _ (fun y h => commutes y (List.mem_cons_of_mem x h))

theorem visit_range (xs : Std.Legacy.Range) (a : σ) (f : σ → τ)
    (u : (x : Nat) → x ∈ xs → σ → Except String σ) (v : (x : Nat) → x ∈ xs → τ → Except String τ)
    (commutes : ∀ x h b, f <$> u x h b = v x h (f b)) :
    f <$> visit xs a u = visit xs (f a) v := by
  simp only [visit,Std.Legacy.Range.forIn'_eq_forIn'_range']
  apply visit_list
  grind
end ObjectBlocks
