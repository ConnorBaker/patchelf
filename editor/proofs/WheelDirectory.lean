import Window
open Editor Header Dynamic Acquisition FileReading
open private Image imageAt image from Editor.Dynamic
namespace Wheel

abbrev Witness (x : Except String α) := {v // x = .ok v}
def acquire (x : Except String α) : Option (Witness x) := (witness x).toOption

private theorem equalSize (src : ByteArray) (ws : Writes)
    (bounded : ∀ w ∈ ws, w.1+w.2.size ≤ src.size) : (emit src ws).size = src.size := by
  induction ws generalizing src with
  | nil => rfl
  | cons w rest ih =>
    obtain ⟨p,b⟩ := w
    have fit := bounded (p,b) List.mem_cons_self
    have eq : (b.copySlice 0 src p b.size).size = src.size := by
      simp [ByteArray.copySlice_eq_append, ←ByteArray.size_data] at *
      omega
    change (emit _ rest).size = _
    rw [ih _ (by rw [eq]; exact fun w h => bounded w (List.mem_cons_of_mem _ h)),eq]

def predicted (src : ByteArray) (ws : Writes) : Option (Witness (image (emit src ws))) :=
  (acquire (imageAt (View.schedule src ws))).map fun x =>
    ⟨x.val,by simpa only [View.schedule_eq] using x.property⟩
end Wheel
