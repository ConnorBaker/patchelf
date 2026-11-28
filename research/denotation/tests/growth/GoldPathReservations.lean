import ElfTheory.Addition

namespace ElfTheory.PathFitting
open Editor.Header

private theorem retire_size (pos : Nat) (held : List Area) (old : ByteArray) :
    (retireBody pos held old).size = old.size + 1 := by
  unfold retireBody
  rw [ByteArray.size_push]
  congr 1
  exact Array.size_mapIdx ..

private theorem numbered (old : ByteArray) (pos k : Nat) (held : List Area)
    (h : k < old.size + 1) (a : Area) (m : a ∈ held) (atByte : a.pos ≤ pos+k ∧ pos+k < a.stop) :
    (retireBody pos held old)[k]! = (old.push 0)[k]! := by
  let body : ByteArray := ⟨old.data.mapIdx fun j b => if held.any (fun t => t.pos ≤ pos+j && pos+j < t.stop) then b else 88⟩
  have sz : body.size = old.size := Array.size_mapIdx ..
  change (body.push 0)[k]! = _
  rw [ByteArray.getElem!_push, ByteArray.getElem!_push, sz]
  split
  · rfl
  · have small : k < old.size := by omega
    rw [getElem!_pos body k (sz ▸ small),getElem!_pos old k small]
    simp only [body,ByteArray.getElem_eq_getElem_data,Array.getElem_mapIdx]
    rw [ite_eq_left (List.any_eq_true.mpr ⟨a,m,by simp [atByte.1,atByte.2]⟩)]

/-- A source wire and the elected readers suffice at every retained byte,
    including an original X and the original terminator. -/
theorem retirement_preserves (src old : ByteArray) (pos : Nat) (held : List Area)
    (room : pos+(old.size+1) ≤ src.size) (wire : src.extract pos (pos+(old.size+1)) = old.push 0) :
    preserves src held [(pos,retireBody pos held old)] := by
  simp only [preserves,List.all_cons,List.all_nil,Bool.and_true,List.all_eq_true]
  intro a ha
  change (decide (max pos a.pos ≥ min (pos + _) a.stop) || _ == _) = true
  simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,retire_size]
  let lo := max pos a.pos; let hi := min (pos+(old.size+1)) a.stop
  by_cases empty : hi ≤ lo
  · exact .inl empty
  right
  have start : pos ≤ lo := Nat.le_max_left ..
  have up : hi ≤ pos+(old.size+1) := Nat.min_le_left ..
  have mem := (ByteArray.extract_eq_extract_iff_getElem (by omega : pos+(old.size+1) ≤ src.size)
    (by simp : 0+(old.size+1) ≤ (old.push 0).size)).mp (by simpa only [Nat.zero_add, ← ByteArray.size_push (bs := old) (b := 0), ByteArray.extract_zero_size] using wire)
  change src.extract lo hi = (retireBody pos held old).extract (lo-pos) (hi-pos)
  rw [show hi = lo + (hi-lo) by omega, show lo+(hi-lo)-pos = lo-pos+(hi-lo) by omega]
  apply (ByteArray.extract_eq_extract_iff_getElem (by omega) (by rw [retire_size]; omega)).mpr
  intro i bound
  have val := numbered old pos (lo-pos+i) held (by omega) a ha (by dsimp [lo,hi,Area.stop] at *; omega)
  have h := mem (lo-pos+i) (by omega)
  simp only [Nat.zero_add] at h
  have hiOld : lo-pos+i < (old.push 0).size := by rw [ByteArray.size_push]; omega
  have hiRaw : lo-pos+i < (retireBody pos held old).size := by rw [retire_size]; omega
  rw [getElem!_pos (retireBody pos held old) (lo-pos+i) hiRaw, getElem!_pos (old.push 0) (lo-pos+i) hiOld] at val
  simpa only [show pos+(lo-pos+i) = lo+i by omega] using h.trans val.symm

/-- An arbitrary reader, evaluated on the source of the spelling writes, has the
    same answer after all the protected wires and the other scalar/tail writes. -/
theorem query_after_retirement (q : Acquisition.Query α) (file : ByteArray) (held : List Area)
    (pre post wires : Writes) (trace : ∀ a ∈ q.spans file, a ∈ held ∧ a.stop ≤ file.size)
    (other : preserves file (q.spans file) (pre ++ post))
    (source : ∀ p ∈ wires, p.1+(p.2.size+1) ≤ file.size ∧
      file.extract p.1 (p.1+(p.2.size+1)) = p.2.push 0) :
    q.run (emit file (pre ++ wires.map (fun (pos,old) => (pos,retireBody pos held old)) ++ post)) =
      q.run file := by
  apply q.locality
  intro area member
  apply OldStorage.emit_keeps file _ (q.spans file) area _ member (trace area member).2
  simp only [preserves,List.all_append,Bool.and_eq_true] at other ⊢
  refine ⟨⟨other.1,?_⟩,other.2⟩
  rw [List.all_map,List.all_eq_true]
  rintro ⟨pos,old⟩ m
  have w := source (pos,old) m
  have keep := retirement_preserves file old pos held w.1 w.2
  simp only [preserves,List.all_cons,List.all_nil,Bool.and_true,List.all_eq_true,Function.comp_apply] at keep ⊢
  exact fun a m => keep a (trace a m).1

end ElfTheory.PathFitting
