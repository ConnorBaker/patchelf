import Window
open Editor Header Dynamic Acquisition FileReading
open private Image imageAt image from Editor.Dynamic
namespace Wheel

abbrev Witness (x : Except String α) := {v // x = .ok v}
def acquire (x : Except String α) : Option (Witness x) := (witness x).toOption

private theorem equalSize (src : ByteArray) (ws : Writes)
    (bounded : ∀ w ∈ ws, w.1+w.2.size ≤ src.size) : (emit src ws).size = src.size :=
  OldStorage.emit_bounded_size src ws bounded

def predicted (src : ByteArray) (ws : Writes) : Option (Witness (image (emit src ws))) :=
  (acquire (imageAt (View.schedule src ws))).map fun x =>
    ⟨x.val,by simpa only [View.schedule_eq] using x.property⟩
end Wheel
