import Editor.Dynamic
import Installed
namespace Editor.Dynamic
open Header
theorem EOFPool.names (q : EOFPool src name) (later : Writes) (inside : ∀ w ∈ later, w.1+w.2.size ≤ src.size) :
    let out := emit src ((src.size,q.choice.bytes)::(q.later++later))
    q.Means ((Area.mk src.size q.choice.bytes.size).bytes out) := by
  have frame := WindowFile.installedSlice src q.choice.bytes src.size 0 q.choice.bytes.size [] (q.later++later)
    (Nat.le_refl _) (by simp) (fun w hw => .inr (by simpa using (List.mem_append.mp hw).elim (q.bounds w) (inside w)))
  simp only [List.nil_append,Nat.add_zero,Nat.zero_add,ByteArray.extract_zero_size] at frame
  dsimp only; rw [frame]; intro ops rs h r; exact q.resolved h r
end Editor.Dynamic
