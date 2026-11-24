import Local
open Editor Editor.Header Editor.Dynamic Acquisition
open private Image Image.mk Image.operands Image.operandQuery Image.operands_pool from Editor.Dynamic

namespace Fit.Local
/-- The original numeric reader selects its own physical words. A prepared fitting
    assignment may overlap an elected word when its original bytes are retained. -/
def numericPermission (v : Image) (src : ByteArray) (i : Nat) (raw : ByteArray) :=
  i + raw.size ≤ src.size && permits (Image.operandQuery v src.size).run src [(i,raw)]

theorem numeric {src raw : ByteArray} {v : Image} (i : Nat)
    (safe : numericPermission v src i raw = true) :
    let out := emit src [(i,raw)]
    Image.operands (inFile v out) out = Image.operands v src := by
  obtain ⟨room,hold⟩ := Bool.and_eq_true_iff.mp safe
  have bound := of_decide_eq_true room
  have size : (emit src [(i,raw)]).size = src.size := by
    simp [emit,ByteArray.copySlice_eq_append,ByteArray.size_extract]
    omega
  intro out
  change Image.operands _ (emit src [(i,raw)]) = _
  rw [Image.operands_pool]
  unfold Image.operands
  rw [size]
  exact same _ _ _ hold

end Fit.Local
