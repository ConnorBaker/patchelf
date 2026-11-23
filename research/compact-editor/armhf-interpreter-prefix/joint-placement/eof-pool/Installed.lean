import Projection
open Editor Header
namespace WindowFile

/-- A slice of an assigned payload between arbitrary earlier and later writes.
    The file position is bounded by the scheduled size at the write. -/
theorem installedSlice (src raw : ByteArray) (pos i len : Nat) (before after : Writes)
    (fits : pos ≤ (before.foldl put (original src)).len) (within : i+len ≤ raw.size)
    (apart : ∀ w ∈ after, pos+i+len ≤ w.1 ∨ w.1+w.2.size ≤ pos+i) :
    (Area.mk (pos+i) len).bytes (emit src (before++(pos,raw)::after)) = raw.extract i (i+len) := by
  let b := emit src before
  rw [fold_original] at fits
  let first := b.extract 0 pos
  have start : first.size = pos := by simp only [first,ByteArray.size_extract,Nat.sub_zero]; exact Nat.min_eq_left fits
  let out := raw.copySlice 0 b pos raw.size
  let rest := b.extract (pos+raw.size) b.size
  have cut : out = first++raw++rest := by
    unfold out; rw [ByteArray.copySlice_eq_append]; change _ ++ raw.extract 0 (0+raw.size) ++ b.extract (pos+min raw.size (raw.size-0)) b.size = _
    simp only [Nat.zero_add,Nat.sub_zero,Nat.min_self,ByteArray.extract_zero_size,first,rest]
  let a : Area := ⟨pos+i,len⟩
  have end_ : a.stop ≤ (first++raw).size := by simp only [a,Area.stop,ByteArray.size_append,start]; omega
  have bound : a.stop ≤ out.size := by rw [cut,ByteArray.size_append]; omega
  have stored : a.bytes out = raw.extract i (i+len) := by
    rw [cut]; unfold Area.bytes
    rw [ByteArray.extract_append,Nat.sub_eq_zero_of_le end_]
    have empty (n) : rest.extract n 0 = .empty := by simp
    rw [empty,ByteArray.append_empty]
    change (first++raw).extract (pos+i) (pos+i+len) = _
    rw [Nat.add_assoc,ByteArray.extract_append_size_add' start.symm]
  rw [emit,List.foldl_append,List.foldl_cons]
  exact (original_field (ws := after) bound apart).trans stored
end WindowFile
