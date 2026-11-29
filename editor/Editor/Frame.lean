import Editor.Header
import Editor.ByteWindow
open Editor.Header
namespace OldStorage
open ByteArray

/-- A file write starts at the smaller of the requested offset and EOF. -/
theorem copy_window (src raw : ByteArray) (pos : Nat) :
    let start := min pos src.size
    let out := raw.copySlice 0 src pos raw.size
    out.extract start (start+raw.size) = raw ∧ out.size = max src.size (start+raw.size) := by
  rw [copySlice_eq_append]
  simp only [Nat.zero_add,Nat.sub_zero,extract_zero_size]
  have pre : (src.extract 0 pos).size = min pos src.size := by simp [size_extract]
  exact ⟨by rw [← pre]; exact extract_middle ..,
    by simp [size_append,size_extract]; omega⟩


private theorem grows (b raw : ByteArray) (p : Nat) : b.size ≤ (raw.copySlice 0 b p raw.size).size := by
  rw [(copy_window b raw p).2]; exact Nat.le_max_left ..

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
theorem emit_bounded_size (src : ByteArray) (ws : Writes)
    (room : ∀ w ∈ ws, w.1+w.2.size ≤ src.size) : (emit src ws).size = src.size := by
  induction ws generalizing src with
  | nil => rfl
  | cons w rest ih =>
    have fit := room w (.head _)
    have sz : (w.2.copySlice 0 src w.1 w.2.size).size = src.size := (copy_window src w.2 w.1).2.trans (by omega)
    exact (ih _ (fun k h => sz ▸ room k (.tail _ h))).trans sz

theorem emit_apart (src : ByteArray) (ws : Writes) (a : Area) (bound : a.stop ≤ src.size)
    (apart : ∀ w ∈ ws, a.stop ≤ w.1 ∨ w.1+w.2.size ≤ a.pos) : a.bytes (emit src ws) = a.bytes src := by
  apply emit_keeps src ws [a] a _ (by simp) bound
  apply List.all_eq_true.mpr
  rintro ⟨p,b⟩ h
  rcases (show a.stop ≤ p ∨ p+b.size ≤ a.pos from apart (p,b) h) with h|h <;> simp [Std.Rco.HasRcoIntersection.intersection] <;> omega

end OldStorage
