import Editor.StringPool

theorem fixedIndexConflict (original name : ByteArray) (index j : Nat) (inside : j < name.size)
    (different : name.data[j]? ≠ original.data[index+j]?) :
    ¬ ∃ out : ByteArray, Editor.StringPool.lookup out index = .ok name ∧
      out.data[index+j]? = original.data[index+j]? := by
  rintro ⟨out,found,kept⟩
  apply different
  rw [← kept]
  dsimp only [Editor.StringPool.lookup] at found
  split at found
  · rename_i k _
    cases found
    simp only [ByteArray.size, Array.size_extract] at inside
    simp only [Array.getElem?_extract, Nat.zero_add, ByteArray.size, Array.size_extract, Nat.min_self, Nat.sub_zero]
    split <;> (try split) <;> first | rfl | omega
  · contradiction

#print axioms fixedIndexConflict
