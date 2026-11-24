import WheelDirectory
import Batteries.Data.List.Lemmas
open Editor Header
namespace Released
private theorem bindOK {x : Except String α} {f g : α → Except String β}
    (k : ∀ a b, f a = .ok b → g a = .ok b) (success : (x >>= f) = .ok b) : (x >>= g) = .ok b := by
  cases x with
  | ok a => exact k a b success
  | error e => contradiction

theorem rowGrow (f : Format) (x y : Nat) (p : Bool) (base : Nat) (bytes : ByteArray) (start : Nat)
    (more : x ≤ y) (h : readEntry f x p base bytes start = .ok e) : readEntry f y p base bytes start = .ok e := by
  cases p <;> simp [readEntry,entryOf] at h ⊢
  all_goals
    repeat' (apply bindOK (success := h); intro _ _ h)
    split at h <;> split <;> first | exact h | contradiction | omega | (simp_all; omega)
private theorem traverse {xs : List α} {read₁ read₂ : α → Except String β}
    (step : ∀ a b, read₁ a = .ok b → read₂ a = .ok b)
    (h : xs.mapM read₁ = .ok ys) : xs.mapM read₂ = .ok ys := by
  rw [List.mapM_eq_ok_iff_forall₂] at h ⊢
  induction h with | nil => exact .nil | cons eq _ ih => exact .cons (step _ _ eq) ih

theorem rowsGrow (f : Format) (x y : Nat) (p : Bool) (t : TableSpec) (bytes : ByteArray)
    (more : x ≤ y) (h : entries f x p t bytes = .ok e) : entries f y p t bytes = .ok e := by
  simp [entries,bind_pure_comp] at h ⊢
  generalize old : List.mapM (fun i => readEntry f x p (t.pos+i*t.stride) bytes (i*t.stride)) (List.range' 0 t.count) = result at h
  cases result with
  | error err => contradiction
  | ok es =>
    have updated := traverse (read₂ := fun i => readEntry f y p (t.pos+i*t.stride) bytes (i*t.stride))
      (fun i _ => rowGrow f x y p _ bytes _ more) old
    rw [updated]; exact h
end Released
