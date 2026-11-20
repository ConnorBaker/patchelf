import NativePublic
namespace Patchelf.Research.OccupiedPath
open Elf ClassView

private theorem keep {P : β → Prop} (step : α → β → Except String (ForInStep β))
    (preserve : ∀ a b c, P b → step a b = .ok (.yield c) ∨ step a b = .ok (.done c) → P c)
    (xs : List α) (start finish : β) (old : P start) (run : ForIn.forIn xs start step = .ok finish) :
    P finish := by
  induction xs generalizing start with
  | nil => change Except.ok start = _ at run; exact Except.ok.inj run ▸ old
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    cases h : step x start with
    | error e => simp [h,bind,Except.bind] at run
    | ok v => cases v with
      | done c =>
        simp [h,bind,Except.bind,pure,Except.pure] at run
        exact run ▸ preserve x start c old (.inr h)
      | yield c =>
        simp only [h,bind,Except.bind] at run
        exact ih c (preserve x start c old (.inl h)) run

theorem backing_len {v : View} {bytes : ByteArray} {va n : Nat} {s : Span}
    (success : v.backing bytes va n = .ok s) : s.len = n := by
  let P (xs : Array Span) := ∀ x ∈ xs, x.len = n
  unfold View.backing View.backingWith at success
  dsimp only at success
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at success
  generalize he : (ForIn.forIn (List.range' _ _ _) (#[] : Array Span) _ : Except String (Array Span)) = r at success
  cases r with
  | error e => contradiction
  | ok spans =>
    have every : P spans := by
      clear success
      apply keep _ _ _ _ _ (by simp [P]) he
      intro i acc c holds value
      clear he
      rcases value with h|h <;>
        simp only [bind,Except.bind,pure,Except.pure, need] at h <;>
        repeat' (first | split at h | cases h)
      all_goals simp_all [P,Array.mem_push]
      all_goals intro x hx; rcases hx with hx|rfl <;> first | exact holds x hx | rfl
    obtain ⟨l⟩ := spans
    cases l with
    | nil => contradiction
    | cons x l =>
      cases l with
      | nil =>
        change Except.ok x = _ at success
        exact Except.ok.inj success ▸ every x (by simp)
      | cons _ _ =>
        change Except.error _ = _ at success
        contradiction

end Patchelf.Research.OccupiedPath
