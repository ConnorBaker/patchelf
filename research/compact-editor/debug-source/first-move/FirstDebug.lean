import Editor.DynamicPrefixProof
import Frame
import Batteries.Tactic.OpenPrivate
open Editor Header Dynamic
open private scan_frame cell_left cell_right from Editor.DynamicPrefixProof
open private require from Editor.Dynamic
namespace FirstNumeric

/-- The original physical section, including dormant bytes, yields the new ordered reading. -/
theorem prependedBody (f : Format) (body : ByteArray) (n tag value : Nat) (rows : List WordRow)
    (extent : body.size = n*(2*f.width)) (old : wordsIn f body = .ok rows)
    (live : tag ≠ 0) (fits : tag < 256^f.width) (fitsValue : value < 256^f.width) :
    wordsIn f (prefixBytes f [(tag,value)] body) = .ok ((tag,value)::rows) := by
  let row := f.encode tag f.width ++ f.encode value f.width
  have width : row.size = 2*f.width := by simp [row,encode_size]; omega
  have wire : cellAt f row 0 = .ok (tag,value) := by simp [row,wire_pair,Nat.mod_eq_of_lt fits,Nat.mod_eq_of_lt fitsValue]
  have first : cellAt f (row++body) 0 = .ok (tag,value) := by
    rw [cell_left]; exact wire; simp [width]
  have rest := scan_frame f body (row++body) n n 0 1 [] [(tag,value)] rows
    (by rwa [←words_of_scan _ _ _ extent]) (by omega)
    (fun j _ => by simpa [Nat.one_mul] using cell_right f row body 1 j (by simpa using width))
  change wordsIn f (row++body) = _
  rw [words_of_scan f _ (n+1) (by simp [width,extent,Nat.succ_mul]; omega),scanWords,first]
  simpa [bind,Except.bind,live] using rest

private theorem sameSize (src : ByteArray) (ws : Writes)
    (within : ∀ w ∈ ws, w.1+w.2.size ≤ src.size) : (emit src ws).size = src.size := by
  induction ws generalizing src with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨p,b⟩ := w
    have fits := within (p,b) (by simp)
    change p+b.size ≤ src.size at fits
    let earlier := b.copySlice 0 src p b.size
    have size : earlier.size = src.size := by simp [earlier,ByteArray.copySlice_eq_append,ByteArray.size_extract]; omega
    change (emit earlier ws).size = _
    rw [ih earlier (by intro w hw; rw [size]; exact within _ (by simp [hw])),size]

/-- Project an actual ordered write plan through the new section window. All bounds and
    separation are tests on original coordinates and the field writes. -/
theorem appendedWindow (src gap payload : ByteArray) (head fields : Writes)
    (within : ∀ w ∈ head, w.1+w.2.size ≤ src.size)
    (apart : ∀ w ∈ fields, w.1+w.2.size ≤ src.size+gap.size ∨ src.size+gap.size+payload.size ≤ w.1) :
    let a := Area.mk (src.size+gap.size) payload.size
    a.bytes (emit (emit src (head++[(src.size,gap++payload)])) fields) = payload := by
  let a := Area.mk (src.size+gap.size) payload.size
  let first := emit src head
  have size : first.size = src.size := sameSize src head within
  let stage := first++gap++payload
  have stageEq : emit src (head++[(src.size,gap++payload)]) = stage := by
    simp only [emit,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change (gap++payload).copySlice 0 first src.size (gap++payload).size = stage
    rw [←size,ByteArray.copySlice_eq_append]
    simp [stage,ByteArray.append_assoc]
    rw [←ByteArray.size_append,ByteArray.extract_zero_size]
  have stay : preserves stage [a] fields = true := by
    simp only [preserves,List.all_eq_true]
    intro w hw a' ha
    obtain rfl := List.mem_singleton.mp ha
    have h := apart w hw
    have sep : min (w.1+w.2.size) (src.size+gap.size+payload.size) ≤ max w.1 (src.size+gap.size) := by omega
    change (decide (min (w.1+w.2.size) (src.size+gap.size+payload.size) ≤ max w.1 (src.size+gap.size)) || _) = true
    rw [decide_eq_true sep]; rfl
  change a.bytes (emit _ fields) = _
  rw [stageEq,OldStorage.emit_keeps stage fields [a] a stay (by simp)
    (by simp [stage,a,Area.stop,size])]
  exact ByteArray.extract_append_eq_right (by simp [a,size]) (by simp [a,Area.stop,size])

end FirstNumeric
