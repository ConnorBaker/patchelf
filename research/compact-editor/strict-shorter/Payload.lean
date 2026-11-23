import Editor.Interpreter
import Window
open Editor Header
namespace Editor.Source

private theorem grows (src : ByteArray) (ws : Writes) : src.size ≤ (emit src ws).size := by
  induction ws generalizing src with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    apply Nat.le_trans _ (ih (w.2.copySlice 0 src w.1 w.2.size))
    simp [ByteArray.copySlice_eq_append,ByteArray.size_extract]
    omega

theorem path_written (src raw : ByteArray) (ws : Writes) {pos : Nat} (bound : pos+raw.size ≤ src.size) :
    (Area.mk pos raw.size).bytes (emit src (ws ++ [(pos,raw)])) = raw := by
  have fit := Nat.le_trans bound (grows src ws)
  obtain ⟨pre,old,post,off,_,_,hw⟩ := splitWrite (emit src ws) raw pos fit
  simp only [emit,List.foldl_append,List.foldl_cons,List.foldl_nil]
  change (Area.mk pos raw.size).bytes (raw.copySlice 0 (emit src ws) pos raw.size) = raw
  rw [←hw,←off]
  exact middle pre raw post

end Editor.Source
