import Patchelf.Elf.StoredNeeded
namespace Patchelf.Elf.StoredNeeded

private theorem oneCopy_append {body tail bytes : ByteArray} {pos : Nat}
    (fit : pos+bytes.size ≤ body.size) :
    oneCopy (body ++ tail) pos bytes = oneCopy body pos bytes ++ tail := by
  have left : bytes.size ≤ body.size-pos := by omega
  have right : bytes.size ≤ body.size+tail.size-pos := by omega
  have clamp : body.extract (pos+bytes.size) (body.size+tail.size) =
      body.extract (pos+bytes.size) body.size := by
    ext1
    simp [Array.extract_eq_extract_right]
    omega
  simp only [oneCopy,ByteArray.copySlice_eq_append,ByteArray.size_data,ByteArray.size_append,
    Nat.min_eq_left left,Nat.min_eq_left right,Nat.zero_add,Nat.sub_zero,Nat.min_self,
    ByteArray.extract_append, Nat.sub_eq_zero_of_le (show pos ≤ body.size by omega),
    Nat.zero_sub,ByteArray.extract_same,ByteArray.append_empty,Nat.sub_eq_zero_of_le fit,
    Nat.add_sub_cancel_left,ByteArray.extract_zero_size,ByteArray.append_assoc,clamp]

theorem emit_append {body : ByteArray} {ws : Words} {reads : List ClassView.Span}
    (h : Licensed body ws reads) (tail : ByteArray) :
    emit (body ++ tail) ws = emit body ws ++ tail := by
  have fit : ∀ w ∈ ws, w.1.pos+w.2.size ≤ body.size := fun w mem =>
    (h.1 w mem).2.1 ▸ (h.1 w mem).1
  clear h
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change oneCopy (emit (body ++ tail) ws) w.1.pos w.2 = oneCopy (emit body ws) w.1.pos w.2 ++ tail
    rw [ih (fun x mem => fit x (by simp [mem]))]
    apply oneCopy_append
    simpa only [emit_size] using fit w (by simp)

#print axioms emit_append
end Patchelf.Elf.StoredNeeded
