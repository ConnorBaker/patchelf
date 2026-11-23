import Rights
import Historic
open Editor Header
namespace Editor.Source

private def Legal (size : Nat) (a : Area) (w : Nat × ByteArray) := w.1+w.2.size ≤ size ∧
  (a.stop ≤ w.1 ∨ w.1+w.2.size ≤ a.pos ∨ (a.pos=w.1 ∧ a.len=w.2.size))

private theorem place_ok (n : Nat) (a : Area) (w : Nat × ByteArray) (b : ByteArray) :
    (Legacy.place n a w b).isOk = true ↔ Legal n a w := by
  dsimp only [Legacy.place,Legal]
  repeat' split <;> simp_all [Except.isOk,Except.toBool,Bool.or_eq_true] <;> grind

private theorem old_ok (n : Nat) (a : Area) (ws : Writes) (b : ByteArray) :
    (ws.foldlM (fun raw w => Legacy.place n a w raw) b).isOk = true ↔ ∀ w ∈ ws, Legal n a w := by
  induction ws generalizing b with
  | nil => simp [pure,Except.pure,Except.isOk,Except.toBool]
  | cons w ws ih =>
    simp only [List.foldlM_cons,List.mem_cons,forall_eq_or_imp]
    have one := place_ok n a w b
    cases h : Legacy.place n a w b with
    | error e => simp [h,Except.isOk,Except.toBool] at one; simp [one,bind,Except.bind,Except.isOk,Except.toBool]
    | ok v => simp [h,Except.isOk,Except.toBool] at one; simpa only [bind,Except.bind,one,true_and] using ih v

private theorem new_ok (n : Nat) (a : Area) (ws : Writes) :
    (rights n a ws).isOk = true ↔ ∀ w ∈ ws, Legal n a w := by
  induction ws with
  | nil => simp [rights,pure,Except.pure,Except.isOk,Except.toBool]
  | cons w ws ih =>
    rcases w with ⟨i,v⟩
    rw [rights]
    simp only [List.mem_cons,forall_eq_or_imp]
    by_cases fit : i + v.size ≤ n
    · cases h : rights n a ws with
      | error e =>
        rw [h] at ih
        have no : ¬ (∀ w ∈ ws, Legal n a w) := fun hx => Bool.noConfusion (ih.mpr hx)
        simp only [fit,↓reduceDIte,bind,Except.bind,Except.isOk,Except.toBool,no,and_false]
        decide
      | ok r =>
        rw [h] at ih
        have all := ih.mp rfl
        rcases r with ⟨_,⟨_⟩⟩
        try simp only [all,and_true]
        by_cases away : a.stop ≤ i ∨ i+v.size ≤ a.pos <;>
          by_cases eqv : a.pos=i ∧ a.len=v.size <;>
          simp only [fit,away,eqv,↓reduceDIte,bind,Except.bind,pure,Except.pure,Except.isOk,Except.toBool,Legal] <;> grind [Legal]
    · simp [fit,Legal,throw,Except.isOk,Except.toBool]
theorem rights_legacy (src : ByteArray) (a : Area) (ws : Writes) :
    (rights src.size a ws).isOk = (Legacy.span src ws a).isOk := by
  apply Bool.eq_iff_iff.mpr
  exact (new_ok ..).trans (old_ok ..).symm

end Editor.Source
