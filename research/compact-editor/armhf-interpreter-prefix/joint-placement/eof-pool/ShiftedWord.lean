import Editor.Dynamic
import Installed
namespace Editor.Dynamic
open Header

/-- A DYNAMIC prefix copies the old cell interval after its new wire rows.
    A resident word inside that interval has a translated file coordinate. -/
private theorem shifted_bytes (b lead : ByteArray) (atFile end_ : Nat) (a : Area)
    (owned : atFile ≤ a.pos ∧ a.stop ≤ end_ ∧ end_ ≤ b.size) :
    let raw := lead ++ b.extract atFile end_
    (Area.mk (a.pos+lead.size) a.len).bytes (raw.copySlice 0 b atFile raw.size) = a.bytes b := by
  let n := a.pos-atFile
  let raw := lead++b.extract atFile end_
  have lo : atFile ≤ b.size := by unfold Area.stop at owned; omega
  have off : atFile+(lead.size+n) = a.pos+lead.size := by dsimp [n]; omega
  have fits : lead.size+n+a.len ≤ raw.size := by
    simp [raw,n,Nat.min_eq_left owned.2.2]; unfold Area.stop at owned; omega
  have bytes := WindowFile.installedSlice b raw atFile (lead.size+n) a.len [] [] (show atFile ≤ b.size from lo) fits (by simp)
  rw [off] at bytes; refine bytes.trans ?_
  unfold raw; rw [Nat.add_assoc,ByteArray.extract_append_size_add,ByteArray.extract_extract]
  unfold Area.bytes Area.stop; congr 1 <;> dsimp [n] <;> unfold Area.stop at owned <;> omega

/-- The source either enrolls an in-table word copied by the prefix, or a
    stationary word declared separately. Only old file extents license it. -/
theorem retained_word {src name} (q : EOFPool src name) (area : Area) (lead : ByteArray)
    (atFile end_ : Nat) (moving : Bool) (bound : area.stop ≤ src.size)
    (room : end_ ≤ src.size)
    (away : ∀ w ∈ (src.size,q.choice.bytes)::q.later, area.stop ≤ w.1 ∨ w.1+w.2.size ≤ area.pos)
    (enrolled : if moving then atFile ≤ area.pos ∧ area.stop ≤ end_ else
      area.stop ≤ atFile ∨ atFile+lead.size+(end_-atFile) ≤ area.pos) :
    let placed := emit src ((src.size,q.choice.bytes)::q.later)
    let raw := lead++placed.extract atFile end_
    let out := raw.copySlice 0 placed atFile raw.size
    (Area.mk (if moving then area.pos+lead.size else area.pos) area.len).bytes out = area.bytes src := by
  have same := WindowFile.original_field bound away
  let placed := emit src ((src.size,q.choice.bytes)::q.later)
  have grows (b : ByteArray) (ws : Writes) : b.size ≤ (emit b ws).size := by
    induction ws generalizing b with
    | nil => exact Nat.le_refl _
    | cons w ws ih =>
      refine Nat.le_trans ?_ (ih (w.2.copySlice 0 b w.1 w.2.size))
      simp [ByteArray.copySlice_eq_append]; omega
  have fits : end_ ≤ placed.size := Nat.le_trans room (grows ..)
  cases moving with
  | true => exact (shifted_bytes placed lead atFile end_ area ⟨enrolled.1,enrolled.2,fits⟩).trans same
  | false =>
    let raw := lead++placed.extract atFile end_
    have dis : area.stop ≤ atFile ∨ atFile+raw.size ≤ area.pos := by
      simpa [raw,Nat.min_eq_left fits,Nat.add_assoc] using enrolled
    have frame := WindowFile.original_field (b := placed) (ws := [(atFile,raw)]) (Nat.le_trans bound (grows ..))
      (by intro w hw; simp at hw; subst w; exact dis)
    exact frame.trans same
end Editor.Dynamic
