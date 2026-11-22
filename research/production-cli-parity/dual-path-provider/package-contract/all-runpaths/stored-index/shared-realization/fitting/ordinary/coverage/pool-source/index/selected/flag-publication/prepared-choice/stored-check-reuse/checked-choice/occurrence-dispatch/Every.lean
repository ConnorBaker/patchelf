module
public import Patchelf.CLI.PathOccurrences
@[expose] public section
namespace OccurrenceOrder

theorem every {op : α → Except ε β} {new : β → γ} {old : α → γ} {many : α → Bool}
    (one : ∀ a b, op a = .ok b → new b = old a → many a = false)
    {xs : List α} {ys : List β} (scan : xs.mapM op = .ok ys) (equal : ys.map new = xs.map old) : xs.any many = false := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases h : op x <;> cases t : List.mapM op xs <;> simp [h, t, bind, Except.bind, pure, Except.pure] at scan
    subst ys
    obtain ⟨head,tail⟩ := List.cons.inj equal
    simp [one _ _ h head, ih t tail]

theorem everyArray {op : α → Except ε β} {new : β → γ} {old : α → γ} {many : α → Bool}
    (one : ∀ a b, op a = .ok b → new b = old a → many a = false)
    {xs : Array α} {ys : Array β} (scan : xs.mapM op = .ok ys) (equal : ys.map new = xs.map old) :
    xs.any many = false := by
  rw [Array.mapM_eq_mapM_toList] at scan
  cases h : xs.toList.mapM op <;> simp [h, Functor.map, Except.map] at scan
  subst ys
  simpa using every one h (by simpa using congrArg Array.toList equal)
