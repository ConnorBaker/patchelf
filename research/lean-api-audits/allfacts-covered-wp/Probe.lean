import Certify
import Std.Do
open Std.Do

def wpSuccess (x : Except String α) : Prop :=
  ⊢ₛ wp⟦x⟧ post⟨fun _ => ⌜True⌝, fun _ => ⌜False⌝⟩

theorem wpSuccess_iff (x : Except String α) : wpSuccess x ↔ x.isOk=true := by
  cases x <;> simp [wpSuccess, wp, ExceptT.run, Id.run,
    PredTrans.apply_pushExcept, PredTrans.apply_Pure_pure, Except.instWP._aux_1,
    Except.isOk,Except.toBool]
