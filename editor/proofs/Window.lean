import FileReading
open Editor.Header Acquisition
namespace Wheel
/-- A read-only byte sequence observed by its extent and half-open windows. -/
@[ext] structure View where
  size : Nat
  read : Nat → Nat → ByteArray

namespace View
def source (b : ByteArray) : View := ⟨b.size,b.extract⟩
theorem source_size (b : ByteArray) : (source b).size = b.size := rfl

def cut (v : View) (start stop : Nat) : View :=
  ⟨min stop v.size - start, fun i j => v.read (start+i) (min (start+j) stop)⟩

def join (x y : View) : View := ⟨x.size+y.size,fun i j =>
  if j ≤ x.size then x.read i j else if x.size ≤ i then y.read (i-x.size) (j-x.size)
  else x.read i j ++ y.read (i-x.size) (j-x.size)⟩

def write (v : View) (w : Nat × ByteArray) :=
  ((v.cut 0 w.1).join (source w.2)).join (v.cut (w.1+w.2.size) v.size)

theorem cut_source (b : ByteArray) (i j : Nat) : (source b).cut i j = source (b.extract i j) := by
  ext : 1
  · exact ByteArray.size_extract.symm
  · funext k l; exact ByteArray.extract_extract.symm

theorem join_source (a b : ByteArray) : (source a).join (source b) = source (a++b) := by
  ext : 1
  · exact ByteArray.size_append.symm
  · funext i j
    change (if j ≤ a.size then a.extract i j else if a.size ≤ i then b.extract (i-a.size) (j-a.size)
      else a.extract i j ++ b.extract (i-a.size) (j-a.size)) = (a++b).extract i j
    rw [ByteArray.extract_append]
    by_cases left : j ≤ a.size
    · rw [ite_eq_left left,ByteArray.extract_eq_empty_iff.mpr (show min (j-a.size) b.size ≤ i-a.size by omega),ByteArray.append_empty]
    · rw [ite_eq_right left]
      by_cases right : a.size ≤ i
      · rw [ite_eq_left right,ByteArray.extract_eq_empty_iff.mpr (show min j a.size ≤ i by omega),ByteArray.empty_append]
      · rw [ite_eq_right right]

theorem write_source (b : ByteArray) (w : Nat × ByteArray) :
    (source b).write w = source (w.2.copySlice 0 b w.1 w.2.size) := by
  change ((source b).cut 0 w.1 |>.join (source w.2) |>.join ((source b).cut (w.1+w.2.size) b.size)) = _
  simp only [cut_source,join_source,ByteArray.copySlice_eq_append,Nat.zero_add,
    Nat.sub_zero,ByteArray.extract_zero_size,Std.min_self,ByteArray.size_data]

def schedule (b : ByteArray) (ws : Writes) := ws.foldl write (source b)

theorem schedule_eq (b : ByteArray) (ws : Writes) : schedule b ws = source (emit b ws) := by
  induction ws generalizing b with
  | nil => rfl
  | cons w ws ih => simpa only [schedule,List.foldl_cons,write_source,emit] using ih (w.2.copySlice 0 b w.1 w.2.size)

def run (v : View) : Query α → α
  | .done a => a
  | .bytes a k => v.run (k (v.read a.pos a.stop))

theorem run_source (b : ByteArray) (q : Query α) : (source b).run q = q.run b := by
  induction q with
  | done => rfl
  | bytes a k ih => exact ih _

end View
end Wheel

namespace Fit
open Wheel
def projected (src : ByteArray) (ws : Writes) (a : Area) :=
  (View.schedule src ws).read a.pos a.stop

theorem window (src : ByteArray) (ws : Writes) (a : Area) (_room : a.stop ≤ src.size) :
    a.bytes (emit src ws) = projected src ws a := by rw [projected,View.schedule_eq]; rfl
end Fit
