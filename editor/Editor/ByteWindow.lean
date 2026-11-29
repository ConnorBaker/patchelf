import Init.Data.ByteArray.Lemmas

namespace ByteArray

theorem extract_middle (pre raw post : ByteArray) :
    (pre ++ raw ++ post).extract pre.size (pre.size+raw.size) = raw := by
  rw [← size_append,extract_append_size_left,extract_append_eq_right rfl (by simp)]

theorem copy_middle (pre old raw post : ByteArray) (h : raw.size = old.size) :
    raw.copySlice 0 (pre++old++post) pre.size raw.size = pre++raw++post := by
  rw [copySlice_eq_append]
  simp only [Nat.zero_add,Nat.sub_zero,extract_zero_size]
  rw [show (pre++old++post).extract 0 pre.size = pre by rw [append_assoc,extract_append_eq_left rfl],
    extract_append_eq_right (by simp [h]) (by simp [Nat.add_assoc])]

end ByteArray
