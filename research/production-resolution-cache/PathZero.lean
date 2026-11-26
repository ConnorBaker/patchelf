import ElfTheory.PathFitting

namespace PathZero
open Editor Editor.Header ElfTheory

/-- A zero window cannot enter a positive-width region whose every byte is nonzero. -/
theorem replace_clean (pre old new post : ByteArray) (a : Area) (width : new.size = old.size)
    (clean : 0 ∉ old.data) (zero : a.bytes (pre ++ old ++ post) = ⟨Array.replicate a.len 0⟩) :
    a.bytes (pre ++ new ++ post) = a.bytes (pre ++ old ++ post) := by
  by_cases vacant : old.size = 0
  · rw [ByteArray.size_eq_zero_iff.mp vacant,ByteArray.size_eq_zero_iff.mp (width.trans vacant)]
  by_cases empty : a.len = 0
  · simp [Area.bytes,Area.stop,empty]
  apply a.bytes_replace _ _ _ _ width
  apply Classical.byContradiction
  intro overlap
  let i := max a.pos pre.size
  have inside : i-pre.size < old.size := by dsimp [i]; dsimp [Area.stop] at overlap; omega
  have there : i-a.pos < a.len := by dsimp [i]; dsimp [Area.stop] at overlap; omega
  have val := congrArg (fun b : ByteArray => b[i-a.pos]!) zero
  have address : a.pos+(i-a.pos) = i := by dsimp [i]; omega
  have hi : i-a.pos < (a.bytes (pre++old++post)).size := by rw [zero]; exact lt_of_lt_of_eq there (Array.size_replicate ..).symm
  have bound : i < (pre++old).size := by simp; dsimp [i] at *; omega
  have no : ¬i < pre.size := by dsimp [i]; omega
  have touched : (a.bytes (pre++old++post))[i-a.pos]! = old[i-pre.size] := by
    rw [getElem!_pos (a.bytes (pre++old++post)) _ hi]
    simp only [Area.bytes,ByteArray.getElem_extract,address,ByteArray.getElem_append_left bound,
      ByteArray.getElem_append_right (by omega : pre.size ≤ i)]
  have z : (ByteArray.mk (Array.replicate a.len 0))[i-a.pos]! = 0 := by
    rw [getElem!_pos (ByteArray.mk (Array.replicate a.len 0)) _ (by simpa only [ByteArray.size,Array.size_replicate] using there)]
    exact Array.getElem_replicate ..
  rw [touched,z] at val
  exact clean (val ▸ (Array.getElem_mem (xs := old.data) inside))

private theorem append_push (a b : ByteArray) : a ++ b.push 0 = (a++b).push 0 := by
  ext1; simp only [ByteArray.data_append,ByteArray.data_push,Array.append_push]

/-- Fitting a path preserves any previously zero bounded window, including its old terminator. -/
theorem keeps (s : PathFitting.Slot src name) (a : Area)
    (zero : a.bytes src = ⟨Array.replicate a.len 0⟩) : a.bytes (emit src s.writes) = a.bytes src := by
  have seen := (Indirect.spelling_extract_iff.mp s.oldName).1
  obtain ⟨room,wire⟩ := StringPool.lookup_wire seen
  let pre := src.extract 0 s.pos
  let post := src.extract (s.pos+(s.old.size+1)) src.size
  have start : pre.size = s.pos := by simp [pre,ByteArray.size_extract]; dsimp [PathFitting.Slot.pos]; omega
  have original : pre ++ s.old.push 0 ++ post = src := by rw [← wire]; simp [pre,post,Nat.max_eq_right room]
  obtain ⟨body,fill⟩ : ∃ b : ByteArray, StringPool.fillPath s.old name s.free = b.push 0 := by
    unfold StringPool.fillPath; exact ⟨_,append_push ..⟩
  have width : body.size = s.old.size := by simpa [fill] using StringPool.fillPath_size s.old name s.free
  have tail (b : ByteArray) : b.push 0 = b ++ ByteArray.empty.push 0 := by simp [append_push]
  have out : emit src s.writes = pre ++ StringPool.fillPath s.old name s.free ++ post := by
    simp [PathFitting.Slot.writes,emit,ByteArray.copySlice_eq_append,pre,post]
  have before := congrArg a.bytes original
  rw [out,← before,fill,tail body,tail s.old]
  have z := before.trans zero
  rw [tail s.old] at z
  simpa only [ByteArray.append_assoc] using replace_clean pre s.old body (ByteArray.empty.push 0 ++ post) a width
    (StringPool.lookup_iff_wire.mp seen).1 (by simpa only [ByteArray.append_assoc] using z)

end PathZero
