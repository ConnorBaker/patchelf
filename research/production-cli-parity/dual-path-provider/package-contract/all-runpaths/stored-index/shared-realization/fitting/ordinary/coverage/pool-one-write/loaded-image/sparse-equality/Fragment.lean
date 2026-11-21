import Blocks
namespace ObjectBlocks
/-- The file-fragment loop takes a direct slice for a complete block. -/
def overwrite (part old : ByteArray) (pos : Nat) : ByteArray :=
  if part.size == old.size then part else part.copySlice 0 old pos part.size

theorem overwrite_size {part old : ByteArray} {pos : Nat} (fits : pos+part.size ≤ old.size) :
    (overwrite part old pos).size = old.size := by
  unfold overwrite
  split <;> simp_all [ByteArray.copySlice_eq_append] <;> omega

theorem overwrite_read {part old : ByteArray} {pos i : Nat} (fits : pos+part.size ≤ old.size)
    (hi : i < old.size) :
    (overwrite part old pos)[i]? =
      if pos ≤ i ∧ i < pos+part.size then part[i-pos]? else old[i]? := by
  have out : i < (overwrite part old pos).size := by rwa [overwrite_size fits]
  unfold overwrite
  split
  · rename_i full
    simp only [beq_iff_eq] at full
    have : pos = 0 := by omega
    simp [this, hi, full, getElem?_pos]
  · rw [ByteArray.copySlice_eq_append]
    simp only [Nat.zero_add, ByteArray.size_data, Nat.sub_zero, Nat.min_self,
      ByteArray.extract_zero_size]
    have left : (old.extract 0 pos).size = pos := by simp; omega
    have middle : (old.extract 0 pos ++ part).size = pos+part.size := by simp [left]
    rw [getElem?_pos _ i (by simp [middle]; omega)]
    by_cases h1 : i < pos
    · rw [ByteArray.getElem_append_left (by omega),ByteArray.getElem_append_left (by omega),
        ByteArray.getElem_extract]
      simp [Nat.not_le_of_lt h1]
    · by_cases h2 : i < pos+part.size
      · rw [ByteArray.getElem_append_left (by omega),ByteArray.getElem_append_right (by omega)]
        simp [h2, Nat.le_of_not_lt h1, left, getElem?_pos part (i-pos) (by omega : i-pos < part.size)]
      · rw [ByteArray.getElem_append_right (by omega),ByteArray.getElem_extract]
        simp [h2,middle,show pos+part.size+(i-(pos+part.size))=i by omega]

def put (p : Payload) (k pos : Nat) (part : ByteArray) : Payload :=
  (p.1,p.2.insert k (if part.size == width p.1 k then part else
    part.copySlice 0 (block p k) pos part.size))

theorem put_eq {p : Payload} (hp : Normal p) (k pos : Nat) (part : ByteArray) :
    put p k pos part = (p.1,p.2.insert k (overwrite part (block p k) pos)) := by
  simp [put,overwrite,block_size hp]

theorem put_read {p : Payload} (hp : Normal p) {part : ByteArray} {k pos j : Nat}
    (fits : pos+part.size ≤ width p.1 k) (hj : j < width p.1 k) :
    (block (put p k pos part) k)[j]? =
      if pos ≤ j ∧ j < pos+part.size then part[j-pos]? else (block p k)[j]? := by
  rw [put_eq hp]
  dsimp [block]
  rw [Std.ExtHashMap.getElem?_insert_self]
  exact overwrite_read (old := block p k) (by rwa [block_size hp]) (by rwa [block_size hp])

theorem put_normal {p : Payload} (hp : Normal p) {part : ByteArray} {k pos : Nat}
    (fits : pos+part.size ≤ width p.1 k) (nz : part.data.all (· == 0) = false) :
    Normal (put p k pos part) := by
  have bound : pos+part.size ≤ (block p k).size := by rwa [block_size hp]
  obtain ⟨i,hi,hv⟩ := Array.all_eq_false.mp nz
  have hi' : i < part.size := hi
  have seen := overwrite_read (part := part) (pos := pos) (i := pos+i) bound (by omega)
  simp only [Nat.le_add_right, Nat.add_lt_add_iff_left, hi', and_self, ↓reduceIte,
    Nat.add_sub_cancel_left, getElem?_pos part i hi'] at seen
  rw [put_eq hp]
  apply insert_normal hp ((overwrite_size bound).trans (block_size hp k))
  apply Array.any_eq_true.mpr
  have hindex : pos+i < (overwrite part (block p k) pos).size := by rw [overwrite_size bound]; omega
  rw [getElem?_pos (overwrite part (block p k) pos) (pos+i) hindex,Option.some.injEq] at seen
  refine ⟨pos+i, hindex, ?_⟩
  rw [← ByteArray.getElem_eq_getElem_data, seen]
  simpa [bne_iff_ne,ByteArray.getElem_eq_getElem_data] using hv

theorem put_other (p : Payload) (k pos : Nat) (part : ByteArray) (h : l ≠ k) :
    block (put p k pos part) l = block p l := by simp [put,block,Std.ExtHashMap.getElem?_insert,h.symm]
end ObjectBlocks
