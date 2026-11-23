import Editor.Header
open Editor Header

namespace Editor.Source

theorem middle (pre raw post : ByteArray) :
    (pre ++ raw ++ post).extract pre.size (pre.size+raw.size) = raw := by
  rw [← ByteArray.size_append,ByteArray.extract_append_size_left]
  exact ByteArray.extract_append_eq_right rfl (by simp)

def place (size : Nat) (a : Area) (w : Nat × ByteArray) (old : ByteArray) : Except String ByteArray :=
  if w.1+w.2.size > size then .error "write exceeds original file"
  else if a.stop ≤ w.1 || w.1+w.2.size ≤ a.pos then .ok old
  else if a.pos == w.1 && a.len == w.2.size then .ok w.2
  else .error "partially assigned field"

private theorem place_ok (src old : ByteArray) (a : Area) (w : Nat × ByteArray) {raw}
    (original : a.bytes src = old) (h : place src.size a w old = .ok raw) :
    let out := w.2.copySlice 0 src w.1 w.2.size
    out.size = src.size ∧ a.bytes out = raw := by
  have bound : w.1+w.2.size ≤ src.size := by
    by_cases good : w.1+w.2.size ≤ src.size
    · exact good
    · simp [place, Nat.lt_of_not_ge good] at h
  obtain ⟨pre,was,post,start,width,hsrc,hw⟩ := splitWrite src w.2 w.1 bound
  have sz : (pre ++ w.2 ++ post).size = src.size := by rw [←hsrc]; simp [width]
  refine ⟨hw ▸ sz,?_⟩
  simp only [place,Nat.not_lt_of_ge bound,↓reduceIte] at h
  split at h
  · rename_i away
    simp [Bool.or_eq_true] at away
    have eq := a.bytes_replace pre was w.2 post width.symm (by simpa [start,width] using away)
    rw [hw,hsrc,original] at eq
    cases h; exact eq
  · split at h
    · rename_i assigned
      simp at assigned
      cases h
      rw [←hw]
      simpa [Area.bytes,Area.stop,assigned.1,assigned.2,start] using middle pre w.2 post
    · contradiction

def span (src : ByteArray) (ws : Writes) (a : Area) : Except String ByteArray :=
  ws.foldlM (fun raw w => place src.size a w raw) (a.bytes src)

theorem span_ok (src : ByteArray) (ws : Writes) (a : Area) {raw}
    (h : span src ws a = .ok raw) : (emit src ws).size = src.size ∧ a.bytes (emit src ws) = raw := by
  induction ws generalizing src with
  | nil => simpa [span,emit,pure,Except.pure] using h
  | cons w ws ih =>
    simp only [span,List.foldlM_cons] at h
    cases hp : place src.size a w (a.bytes src) with
    | error msg => simp [hp,bind,Except.bind] at h
    | ok old =>
      simp only [hp,bind,Except.bind] at h
      obtain ⟨size,at_⟩ := place_ok src _ a w rfl hp
      have ht := ih (w.2.copySlice 0 src w.1 w.2.size) (by simpa [span,size,at_] using h)
      exact ⟨ht.1.trans size,ht.2⟩

end Editor.Source
