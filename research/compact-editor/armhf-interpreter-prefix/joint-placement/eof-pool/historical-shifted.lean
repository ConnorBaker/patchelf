import Editor.Dynamic
import OriginalField
namespace Editor.Dynamic
open Header

/-- A DYNAMIC prefix copies the old cell interval after its new wire rows.
    A resident word inside that interval has a translated file coordinate. -/
private theorem shifted_bytes (b lead : ByteArray) (atFile end_ : Nat) (a : Area)
    (owned : atFile ≤ a.pos ∧ a.stop ≤ end_ ∧ end_ ≤ b.size) :
    let raw := lead ++ b.extract atFile end_
    (Area.mk (a.pos+lead.size) a.len).bytes (raw.copySlice 0 b atFile raw.size) = a.bytes b := by
  let low := b.extract 0 atFile
  have lo : low.size = atFile := by
    simp [low,Nat.min_eq_left (by have := owned.2.2; unfold Area.stop at owned; omega : atFile ≤ b.size)]
  let middle := b.extract atFile end_
  have sz : middle.size = end_-atFile := by simp [middle,Nat.min_eq_left owned.2.2]
  let raw := lead++middle
  let rest := b.extract (atFile+raw.size) b.size
  have eq : raw.copySlice 0 b atFile raw.size = (low++lead)++middle++rest := by
    rw [ByteArray.copySlice_eq_append]
    change _ ++ raw.extract 0 (0+raw.size) ++ b.extract (atFile+min raw.size (raw.size-0)) b.size = _
    simp only [Nat.zero_add,Nat.sub_zero,Nat.min_self,ByteArray.extract_zero_size,raw,ByteArray.append_assoc,low,rest]
  let n := a.pos-atFile
  have p : a.pos+lead.size = (low++lead).size+n := by simp [n,lo]; omega
  have stop : (low++lead).size+(n+a.len) ≤ (low++lead++middle).size := by
    simp [n,sz]; unfold Area.stop at owned; omega
  change (Area.mk (a.pos+lead.size) a.len).bytes (raw.copySlice 0 b atFile raw.size) = _
  rw [eq]; unfold Area.bytes Area.stop; dsimp; rw [p,Nat.add_assoc]
  rw [ByteArray.extract_append]
  have empty (n : Nat) : rest.extract n 0 = ByteArray.empty := by simp
  simp only [Nat.sub_eq_zero_of_le stop,empty,ByteArray.append_empty]
  rw [ByteArray.extract_append_size_add]
  change (b.extract atFile end_).extract n (n+a.len) = _
  rw [ByteArray.extract_extract]; congr 1 <;> dsimp [n] <;> unfold Area.stop at owned <;> omega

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
