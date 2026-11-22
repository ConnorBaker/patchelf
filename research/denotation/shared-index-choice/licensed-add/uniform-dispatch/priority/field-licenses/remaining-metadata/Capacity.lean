import Patchelf.Elf.ClassView

open Patchelf.Elf ClassView

namespace DynamicCapacity

private theorem strict_scan (read : Nat → Except String (Slot → Nat)) (err : String)
    (fuel i : Nat) (before rows : Array (Nat × Nat))
    (old : stoppedRows read (fun _ => .error err) fuel i before = .ok rows) :
    before.size ≤ rows.size ∧ ∀ n,
      stoppedRows read (fun _ => .error err) n i before = .ok rows ↔ rows.size < before.size + n := by
  induction fuel generalizing i before with
  | zero => simp [stoppedRows] at old
  | succ fuel ih =>
    cases h : read i with
    | error e => simp [stoppedRows,h,bind,Except.bind] at old
    | ok row =>
      by_cases stop : row .tag = 0
      · simp [stoppedRows,h,stop,bind,Except.bind,pure,Except.pure] at old
        subst rows
        refine ⟨Nat.le_refl _,fun n => ?_⟩
        cases n <;> simp [stoppedRows,h,stop,bind,Except.bind,pure,Except.pure]
      · simp [stoppedRows,h,stop,bind,Except.bind] at old
        obtain ⟨le,iff⟩ := ih _ _ old
        simp only [Array.size_push] at le iff
        refine ⟨by omega,fun n => ?_⟩
        cases n with
        | zero => simp [stoppedRows]; omega
        | succ n =>
          simp [stoppedRows,h,stop,bind,Except.bind,pure,Except.pure]
          rw [iff]
          omega

/-- For an originally terminated table, replacing its declared capacity at the same
    file offset leaves exactly the old rows whenever the new bound includes the stop.
    Bounds and record alignment are still required for the new complete declaration. -/
theorem rows_iff (f : Format) (src : ByteArray) (offset oldLen newLen : Nat)
    (rows : Array (Nat × Nat)) (old : f.rows src ⟨offset,oldLen⟩ true = .ok rows)
    : f.rows src ⟨offset,newLen⟩ true = .ok rows ↔
      (Span.mk offset newLen).within src.size = true ∧
      newLen % f.dynamic.size = 0 ∧ rows.size < newLen / f.dynamic.size := by
  unfold Format.rows at old ⊢
  dsimp only at old ⊢
  split at old <;> simp_all [bind,Except.bind,pure,Except.pure]
  split <;> simp_all
  simpa using (strict_scan _ "unterminated dynamic table" _ 0 #[] rows old).2 (newLen / f.dynamic.size)

end DynamicCapacity
