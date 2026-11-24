import Fresh
open Editor Header

namespace ExistingLoad

private theorem fit_size (b : ByteArray) (ws : Writes)
    (inside : ∀ w ∈ ws, w.1+w.2.size ≤ b.size) : (emit b ws).size = b.size := by
  induction ws generalizing b with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨p,raw⟩ := row
    have h := inside (p,raw) (by simp)
    change p + raw.size ≤ b.size at h
    have same : (raw.copySlice 0 b p raw.size).size = b.size := by
      simp [ByteArray.copySlice_eq_append,ByteArray.size_extract]
      omega
    change (emit _ rest).size = b.size
    rw [ih, same]
    intro w hw
    exact same ▸ inside w (by simp [hw])

theorem program_table (src : ByteArray) (ws : Writes) (spec : TableSpec)
    (original : tableSpec (src.extract 0 64) true = .ok spec)
    (head : 64 ≤ src.size) (directory : spec.pos+spec.stride*spec.count ≤ src.size)
    (within : ∀ w ∈ ws, w.1+w.2.size ≤ src.size)
    (framed : preserves src [⟨0,64⟩,⟨spec.pos,spec.stride*spec.count⟩] ws) :
    table (emit src ws) ((emit src ws).extract 0 64) true = table src (src.extract 0 64) true := by
  have header : (emit src ws).extract 0 64 = src.extract 0 64 :=
    OldStorage.emit_keeps src ws _ ⟨0,64⟩ framed (by simp) head
  have bytes : (emit src ws).extract spec.pos (spec.pos+spec.stride*spec.count) =
    src.extract spec.pos (spec.pos+spec.stride*spec.count) :=
    OldStorage.emit_keeps src ws _ ⟨spec.pos,spec.stride*spec.count⟩ framed (by simp) directory
  simp [table,header,original,fit_size _ _ within,bytes,bind,Except.bind]

private theorem write_after (src suffix : ByteArray) (a : Area)
    (room : a.stop+suffix.size ≤ src.size) :
    (Area.mk a.pos (a.len+suffix.size)).bytes (suffix.copySlice 0 src a.stop suffix.size) = a.bytes src ++ suffix := by
  have off : a.pos ≤ a.stop := by unfold Area.stop; omega
  have leftSize : (src.extract 0 a.stop).size = a.stop := by simp [ByteArray.size_extract]; omega
  have right : (src.extract 0 a.stop ++ suffix).size = a.stop+suffix.size := by simp [leftSize]
  have toEnd : a.pos + (a.len + suffix.size) = a.stop+suffix.size := by unfold Area.stop; omega
  change (suffix.copySlice 0 src a.stop suffix.size).extract a.pos (a.pos+(a.len+suffix.size)) =
    src.extract a.pos a.stop ++ suffix
  rw [toEnd]
  simp only [ByteArray.copySlice_eq_append,Nat.zero_add,Nat.sub_zero,ByteArray.extract_zero_size]
  rw [ByteArray.extract_append, right, Nat.sub_self]
  simp only [show ∀ (b : ByteArray) i, b.extract i 0 = .empty from fun b i => ByteArray.extract_eq_empty_iff.mpr (by simp),ByteArray.append_empty]
  rw [ByteArray.extract_append,leftSize,Nat.sub_eq_zero_of_le off,Nat.add_sub_cancel_left,ByteArray.extract_zero_size,
    ByteArray.extract_extract]
  rw [Nat.zero_add,Nat.zero_add,Nat.min_eq_right (by omega)]

open private Image Image.strtab Image.pool from Editor.Dynamic

theorem appended_pool (src pool tail : ByteArray) (a : Area) (ws : Writes)
    (old : a.bytes src = pool) (size : a.len = pool.size) (room : a.stop+tail.size ≤ src.size)
    (apart : ∀ w ∈ ws, w.1+w.2.size ≤ a.pos ∨ a.pos+(pool++tail).size ≤ w.1) :
    (Area.mk a.pos (pool++tail).size).bytes
      (emit src ((a.stop,(pool++tail).extract pool.size (pool++tail).size) :: ws)) = pool++tail := by
  have eq : (pool++tail).extract pool.size (pool++tail).size = tail :=
    ByteArray.extract_append_eq_right rfl (by simp)
  rw [eq,ByteArray.size_append,← size]
  let partialFile := tail.copySlice 0 src a.stop tail.size
  let area : Area := ⟨a.pos,a.len+tail.size⟩
  change area.bytes (emit partialFile ws) = _
  have hs : partialFile.size = src.size :=
    fit_size src [(a.stop,tail)] (by intro w hw; simp at hw; subst w; exact room)
  have preserved : preserves partialFile [area] ws := by
    simp only [preserves,List.all_eq_true]
    intro w hw z hz
    have h := apart w hw
    rw [ByteArray.size_append,← size] at h
    simp only [List.mem_singleton] at hz
    subst z
    change (max w.1 a.pos ≥ min (w.1+w.2.size) (a.pos+(a.len+tail.size)) || _) = true
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    apply Or.inl
    omega
  have cover : area.stop ≤ partialFile.size := by
    rw [hs]; change a.pos + (a.len + tail.size) ≤ src.size
    simpa only [Area.stop,Nat.add_assoc] using room
  exact (OldStorage.emit_keeps partialFile ws _ area preserved (by simp) cover).trans
    ((write_after src tail a room).trans (congrArg (· ++ tail) old))

end ExistingLoad
