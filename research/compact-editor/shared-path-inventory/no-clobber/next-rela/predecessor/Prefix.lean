import Editor.StringPool

open Editor.StringPool

/-- Read the new name at 1 and every old string after translating its index.
    The ABI's distinguished zero index stays zero. -/
theorem prefixNames (pool name kept : ByteArray) (zero : lookup pool 0 = .ok .empty)
    (clean : 0 ∉ name.data) :
    let pre := ByteArray.empty.push 0 ++ name.push 0 ++ kept
    let out := pre ++ pool
    lookup out 1 = .ok name ∧
      ∀ i, lookup out (if i = 0 then 0 else pre.size+i) = lookup pool i := by
  dsimp only
  refine ⟨retained _ _ (retained _ _ (allocated (ByteArray.empty.push 0) name clean)), fun i => ?_⟩
  split
  · subst i
    rw [zero]
    exact retained _ _ (retained _ _ (retained _ _ (by simpa using allocated ByteArray.empty ByteArray.empty (by simp))))
  · exact lookup_shift ..
