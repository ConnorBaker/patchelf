import Editor.Header
open Editor.Header
namespace OldStorage

private theorem grows (b raw : ByteArray) (p : Nat) : b.size ≤ (raw.copySlice 0 b p raw.size).size := by
  rw [ByteArray.copySlice_eq_append]
  simp [ByteArray.size_extract]
  omega

private theorem readWrite (b raw : ByteArray) (p i : Nat) (hi : i < b.size) :
    (raw.copySlice 0 b p raw.size)[i]'(Nat.lt_of_lt_of_le hi (grows b raw p)) =
      if h : p ≤ i ∧ i < p + raw.size then raw[i-p]'(by omega) else b[i] := by
  have left : (b.extract 0 p).size = min p b.size := by simp [ByteArray.size_extract]
  simp only [ByteArray.copySlice_eq_append,Nat.zero_add,Nat.sub_zero,ByteArray.extract_zero_size]
  by_cases before : i < p
  · rw [dite_eq_right (by omega),ByteArray.getElem_append_left,ByteArray.getElem_append_left,ByteArray.getElem_extract]
    all_goals simp [left,ByteArray.size_append] <;> first | omega | (congr 1 <;> omega)
  · by_cases inRow : i < p + raw.size
    · rw [dite_eq_left (by omega),ByteArray.getElem_append_left,ByteArray.getElem_append_right]
      all_goals simp [left,ByteArray.size_append] <;> first | omega | (congr 1 <;> omega)
    · rw [dite_eq_right (by omega),ByteArray.getElem_append_right,ByteArray.getElem_extract]
      all_goals simp [left,ByteArray.size_append] <;> first | omega | (congr 1 <;> omega)

private theorem sameByte (src raw : ByteArray) (p : Nat) (a : Area) (i : Nat)
    (bound : a.stop ≤ src.size) (inside : a.pos ≤ i ∧ i < a.stop)
    (row : p ≤ i ∧ i < p + raw.size)
    (same : let lo := max p a.pos; let hi := min (p+raw.size) a.stop
      lo ≥ hi || src.extract lo hi == raw.extract (lo-p) (hi-p)) :
    raw[i-p]'(by omega) = src[i]'(by omega) := by
  simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at same
  rcases same with apart | eq
  · omega
  · let lo := max p a.pos
    let hi := min (p+raw.size) a.stop
    have u : lo+(hi-lo) = hi := by dsimp [lo,hi]; omega
    have v : lo-p+(hi-lo) = hi-p := by dsimp [lo,hi]; omega
    change src.extract lo hi = raw.extract (lo-p) (hi-p) at eq
    have eq₁ : src.extract lo (lo+(hi-lo)) = raw.extract (lo-p) (lo-p+(hi-lo)) := by simpa only [u,v] using eq
    have h := (ByteArray.extract_eq_extract_iff_getElem (by dsimp [lo,hi]; omega) (by dsimp [lo,hi]; omega)).mp eq₁ (i-lo) (by dsimp [lo,hi]; omega)
    simpa only [show (lo-p+(i-lo)) = i-p by dsimp [lo]; omega, show (lo+(i-lo))=i by dsimp [lo]; omega] using h.symm

theorem emit_keeps (src : ByteArray) (ws : Writes) (spans : List Area) (a : Area)
    (checked : preserves src spans ws = true) (member : a ∈ spans) (room : a.stop ≤ src.size) :
    a.bytes (emit src ws) = a.bytes src := by
  simp only [preserves,List.all_eq_true] at checked
  have run (todo : Writes) (b : ByteArray) (bound : src.size ≤ b.size)
      (same : ∀ i (hi : a.pos ≤ i ∧ i < a.stop), b[i]'(by omega) = src[i]'(by omega))
      (rows : ∀ x ∈ todo, x ∈ ws) :
      ∃ hb : src.size ≤ (emit b todo).size,
        ∀ i (hi : a.pos ≤ i ∧ i < a.stop), (emit b todo)[i]'(by omega) = src[i]'(by omega) := by
    induction todo generalizing b with
    | nil => exact ⟨bound,same⟩
    | cons r rest ih =>
      obtain ⟨p,raw⟩ := r
      refine ih _ (Nat.le_trans bound (grows b raw p)) ?_ (fun x hx => rows x (by simp [hx]))
      intro i h
      rw [readWrite b raw p i (by omega)]
      split
      · exact sameByte src raw p a i room h (by assumption) (checked (p,raw) (rows _ (by simp)) a member)
      · exact same i h
  obtain ⟨hr,hx⟩ := run ws src (Nat.le_refl _) (fun _ _ => rfl) (fun _ h => h)
  apply (ByteArray.extract_eq_extract_iff_getElem (Nat.le_trans room hr) room).mpr
  intro j hj
  exact hx (a.pos+j) (by unfold Area.stop; omega)
end OldStorage
