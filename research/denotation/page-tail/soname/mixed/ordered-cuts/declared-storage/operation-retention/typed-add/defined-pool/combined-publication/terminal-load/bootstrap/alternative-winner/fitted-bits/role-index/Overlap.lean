import Patchelf.Elf.StoredNeeded

namespace Patchelf.Elf.StringTable

private theorem scannedNonzero (b : ByteArray) (lo n : Nat) (raw : ByteArray) (hn : lo ≤ n)
    (h : findNullFrom b lo n = some raw) (k : Nat) (inRange : n ≤ k ∧ k < lo+raw.size) :
    b[k]? ≠ some 0 := by
  rw [findNullFrom.eq_def] at h
  split at h
  · rename_i pos
    split at h
    · obtain rfl := Option.some.inj h
      simp only [ByteArray.size_extract, Nat.min_eq_left (Nat.le_of_lt pos)] at inRange
      omega
    · rename_i nonzero
      by_cases eq : k = n
      · subst k
        simpa [getElem?_pos b n pos] using nonzero
      · exact scannedNonzero b lo (n+1) raw (by omega) h k (by omega)
  · contradiction
termination_by b.size-n

private theorem inside {st : StringTable} (read : st.lookup i = some raw) (bound : i ≤ j ∧ j < i+raw.size) :
    st.bytes[j]? ≠ some 0 := by
  unfold lookup at read
  split at read
  · contradiction
  · exact scannedNonzero _ _ _ _ (Nat.le_refl _) read _ bound

/-- The intersection of the two closed byte windows is nonempty iff the other row
starts in this occurrence and ends at the same NUL. Includes either empty lookup. -/
theorem overlap_iff {st : StringTable} (oldRead : st.lookup start = some old)
    (nameRead : st.lookup i = some name) (positive : 0 < start) (before : st.bytes[start-1]? = some 0) :
    (i ≤ start+old.size ∧ start ≤ i+name.size) ↔
      (start ≤ i ∧ i ≤ start+old.size ∧ i+name.size = start+old.size) := by
  constructor
  · intro hit
    have fromStart : start ≤ i := by
      apply Classical.byContradiction
      intro earlier
      exact inside nameRead (j := start-1) (by omega) before
    refine ⟨fromStart,hit.1,?_⟩
    apply Classical.byContradiction
    intro different
    by_cases lt : i+name.size < start+old.size
    · exact inside oldRead (j := i+name.size) (by omega) (lookup_window nameRead).1
    · exact inside nameRead (j := start+old.size) (by omega) (lookup_window oldRead).1
  · intro bound
    omega
end Patchelf.Elf.StringTable
#print axioms Patchelf.Elf.StringTable.overlap_iff
