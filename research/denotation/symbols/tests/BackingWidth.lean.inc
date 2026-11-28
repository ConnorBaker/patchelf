private theorem cast_va {src ps i p a b} (h : a=b) (l : ExtendedLoad.Offer src ps i p b) :
    (h ▸ l : ExtendedLoad.Offer src ps i p a).va = l.va := by cases h; rfl
private theorem cast_writes {src ps i p a b} (h : a=b) (l : ExtendedLoad.Offer src ps i p b) :
    (h ▸ l : ExtendedLoad.Offer src ps i p a).writes = l.writes := by cases h; rfl
theorem original_width {src : ByteArray} {o : Removal.Original src true} {p : Entry}
    (h : pool? o = some p) (name : ByteArray) :
    (p.file.bytes src ++ name.push 0).size = p.file.len + name.size + 1 := by
  unfold pool? at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨pool,_,h⟩ := h
  split at h <;> simp_all [guard]
  split at h <;> simp_all [bind, Option.bind]
  subst p
  have bound : o.root.strings.stop ≤ src.size := by grind only
  unfold Area.stop at bound
  simp [Area.bytes,Area.stop,ByteArray.size_extract,Nat.min_eq_left bound,ByteArray.size_append,ByteArray.size_push,Nat.add_assoc]
