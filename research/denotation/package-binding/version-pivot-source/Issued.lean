import Local
import FileRealization
import WheelDirectory
open Editor Header
open private equalSize from WheelDirectory
open private grows readWrite from Editor.Frame
namespace Issued

private def byte (i : Nat) (w : Nat × ByteArray) : Option UInt8 :=
  if h : w.1 ≤ i ∧ i < w.1+w.2.size then some (w.2[i-w.1]'(by omega)) else none

private theorem lastByte (b : ByteArray) (ws : Writes) (i : Nat) (hi : i < b.size) :
    ∃ h : i < (emit b ws).size, (emit b ws)[i]'h = ((ws.reverse.findSome? (byte i)).getD b[i]) := by
  induction ws generalizing b with
  | nil => exact ⟨hi,rfl⟩
  | cons w ws ih =>
    obtain ⟨p,x⟩ := w
    obtain ⟨h,eq⟩ := ih _ (Nat.lt_of_lt_of_le hi (grows b x p))
    refine ⟨h,?_⟩
    change (emit (x.copySlice 0 b p x.size) ws)[i] = _
    rw [eq,readWrite b x p i hi]
    simp only [List.reverse_cons,List.findSome?_append,List.findSome?_singleton]
    cases ws.reverse.findSome? (byte i) <;> simp [byte] <;> split <;> rfl

/-- The last issued write to every original coordinate decides its final byte. -/
theorem preinstall (src : ByteArray) (ws : Writes) (choose : Nat × ByteArray → Bool)
    (room : ∀ w ∈ ws, w.1+w.2.size ≤ src.size) :
    emit (emit src (ws.filter choose)) ws = emit src ws := by
  let xs := ws.filter choose
  have sub : ∀ w ∈ xs, w ∈ ws := fun _ hw => (List.mem_filter.mp hw).1
  have sz := equalSize src xs fun w hw => room w (sub w hw)
  have last := equalSize (emit src xs) ws (by simpa only [sz] using room)
  apply ByteArray.ext_getElem (by rw [last,sz,equalSize src ws room])
  intro i ha hb
  have hi : i < src.size := by rwa [equalSize src ws room] at hb
  rw [(lastByte (emit src xs) ws i (by simpa [sz] using hi)).choose_spec,(lastByte src ws i hi).choose_spec]
  cases winner : ws.reverse.findSome? (byte i) with
  | some => rfl
  | none =>
    have shadow : xs.reverse.findSome? (byte i) = none := List.findSome?_eq_none_iff.mpr fun w hw =>
      List.findSome?_eq_none_iff.mp winner w (List.mem_reverse.mpr (sub w (List.mem_reverse.mp hw)))
    simpa [shadow] using (lastByte src xs i hi).choose_spec
open Acquisition FileReading

def proves? [BEq α] [LawfulBEq α] (q : Query (Except String α)) (src : ByteArray) (ws : Writes)
    (choose : Nat × ByteArray → Bool) (wanted : α) : Option (PLift ((emit src ws).size = src.size ∧ q.run (emit src ws) = .ok wanted)) := do
  let ref := emit src (ws.filter choose)
  let ⟨room,keep⟩ ← verified ((∀ w ∈ ws, w.1+w.2.size ≤ src.size) ∧ Fit.Local.permits q ref ws)
  let ⟨found,read⟩ ← Wheel.acquire (q.run ref)
  let ⟨eq⟩ ← verified ((found == wanted) = true)
  return ⟨equalSize src ws room,by
    rw [← preinstall src ws choose room]
    exact (Fit.Local.same q ref ws keep).trans (read.trans (congrArg Except.ok (beq_iff_eq.mp eq)))⟩
end Issued
