module
public import Patchelf.Elf.ClassViewFrame
public import Patchelf.Elf.ClassDynamicRows
@[expose] public section
namespace Patchelf.Elf.ClassView.DynamicRows

-- Actual Format.rows scanner, factored from the existing production source-stage proof.
private theorem scanUntil {α : Type} (n count : Nat) (room : n < count)
    (states : Nat → α) (done : α) (step : Nat → α → Except String (ForInStep α))
    (next : ∀ i < n, step i (states i) = .ok (.yield (states (i+1))))
    (last : step n (states n) = .ok (.done done)) :
    forIn [:count] (states 0) step = .ok done := by
  have scan (k i : Nat) (sum : i+k = count) (le : i ≤ n) :
      forIn (List.range' i k) (states i) step = .ok done := by
    induction k generalizing i with
    | zero => omega
    | succ k ih =>
      rw [List.range'_succ,List.forIn_cons]
      by_cases stop : i = n
      · subst i; rw [last]; rfl
      · rw [next i (by omega)]
        exact ih (i+1) (by omega) (by omega)
  simpa [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size] using
    scan count 0 (by omega) (by omega)

theorem decode_rows (f : Format) (bytes : ByteArray) (span : Span) (rows : Array (Nat × Nat))
    (inside : span.within bytes.size) (whole : span.len % f.dynamic.size = 0)
    (room : rows.size < span.len/f.dynamic.size)
    (active : ∀ i : Fin rows.size, rows[i].1 ≠ 0 ∧
      f.field bytes f.dynamic (span.pos+i.val*f.dynamic.size) .tag = rows[i].1 ∧
      f.field bytes f.dynamic (span.pos+i.val*f.dynamic.size) .value = rows[i].2)
    (stop : f.field bytes f.dynamic (span.pos+rows.size*f.dynamic.size) .tag = 0) :
    f.rows bytes span = .ok rows := by
  unfold Format.rows
  simp only [inside,whole,beq_self_eq_true,ite_true,pure_bind]
  let states : Nat → MProd (Option (Array (Nat × Nat))) (Array (Nat × Nat)) :=
    fun i => ⟨none,rows.extract 0 i⟩
  let done : MProd (Option (Array (Nat × Nat))) (Array (Nat × Nat)) := ⟨some rows,rows⟩
  have go (loop : Nat → _ → Except String (ForInStep _))
      (next : ∀ i < rows.size, loop i (states i) = .ok (.yield (states (i+1))))
      (last : loop rows.size (states rows.size) = .ok (.done done)) :
      forIn [:span.len/f.dynamic.size] ⟨none,#[]⟩ loop = .ok done := by
    simpa only [states,Array.extract_empty_of_stop_le_start (by omega : 0≤0)] using
      scanUntil _ _ room states done loop next last
  rw [go]
  · rfl
  · intro i hi
    obtain ⟨nz,k,x⟩ := active ⟨i,hi⟩
    simp only [states,k,x,beq_eq_false_iff_ne.mpr nz,Bool.false_eq_true,if_false]
    rw [Array.extract_succ_right (by omega) hi]
    rfl
  · simp [states,done,stop]; rfl


end Patchelf.Elf.ClassView.DynamicRows
