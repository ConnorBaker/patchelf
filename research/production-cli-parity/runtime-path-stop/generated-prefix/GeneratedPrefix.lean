import Patchelf.Elf.RuntimePathStop
namespace Patchelf.Elf.ClassView.RuntimePathStop
open StoredRunpath StoredNeeded

private theorem wordLength (n v : Nat) : (word n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [word,ih]

private theorem unwordBound (xs : List UInt8) : unword xs < 256^xs.length := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    have hb := b.toNat_lt
    simp only [unword, List.length_cons, Nat.pow_succ]
    omega

private theorem scalarBound (f : Format) (src : ByteArray) (s : Span) :
    scalarAt f src s < 256^s.len := by
  unfold scalarAt index
  apply Nat.lt_of_lt_of_le (unwordBound _)
  apply Nat.pow_le_pow_right (by decide)
  cases flag : f.msb <;> simp [digits,flag,Span.bytes] <;> omega

private theorem activeRoom {atRow : Nat → Row} {xs : List Row} {i fuel : Nat}
    (read : active atRow i fuel = .ok xs) : xs.length < fuel := by
  induction fuel generalizing i xs with
  | zero => simp [active] at read
  | succ n ih =>
    by_cases ne : (atRow i).1 = 0
    · simp [active,ne] at read; subst xs; simp
    · simp only [active,beq_iff_eq,ne,if_false] at read
      cases h : active atRow (i+1) n with
      | error e => simp [h,Functor.map,Except.map] at read
      | ok ys =>
        simp [h,Functor.map,Except.map] at read
        subst xs
        simpa using ih h

private theorem someOr (x : Option α) (y : Unit → Option α) :
    (x.orElse y).isSome = true ↔ x.isSome = true ∨ (y ()).isSome = true := by
  cases x <;> simp [Option.orElse]

private theorem cellFound (r : RuntimePathStop.Read) (src : ByteArray) (s : Span) (v : Nat)
    (mem : (s,v) ∈ r.cells) (fit : v < 256^s.len) :
    (cell? src r.head.v.format (r.words src) (r.frame src) s v).isSome := by
  unfold cell?
  rw [someOr]
  simp only [List.findSome?_isSome_iff]
  by_cases same : scalarAt r.head.v.format src s = v
  · left
    have framed : s ∈ r.frame src := by
      simp only [Read.frame, List.mem_append]
      exact Or.inl (Or.inl (Or.inr (List.mem_filterMap.mpr ⟨(s,v),mem,by simp [same]⟩)))
    exact ⟨⟨s,framed⟩,List.mem_attach _ _,by simp [same]⟩
  · right
    let bytes := encode r.head.v.format s.len v
    have written : (s,bytes) ∈ r.words src :=
      List.mem_filterMap.mpr ⟨(s,v),mem,by simp [same,bytes]⟩
    have size : bytes.size = s.len := by
      change (digits _ (word s.len v)).toArray.size = _
      cases h : r.head.v.format.msb <;> simp [digits,h,wordLength]
    refine ⟨⟨(s,bytes),written⟩,List.mem_attach _ _,?_⟩
    have eq : index r.head.v.format (bytes.extract 0 s.len) = v := by
      rw [← size,ByteArray.extract_zero_size]
      exact index_encode fit
    simp [eq]

private theorem fieldWidth (h : Header) (i : Nat) (slot : Slot) (key : slot = .tag ∨ slot = .value) :
    (h.field i slot).len = h.v.format.word := by
  rcases key with rfl | rfl <;> rfl

/-- Every generated position is licensed by the existing certificate search
from the actual old parse, independently of whether competing owners agree. -/
theorem prefix_from_rows (src : ByteArray) (r : RuntimePathStop.Read)
    (source : r.head.rows src = .ok r.rows) :
    (prefix? src (r.words src) (r.frame src) r.head (r.rows.filter DynamicRows.retained)).isSome := by
  let kept := r.rows.filter DynamicRows.retained
  have room : kept.length < r.head.capacity := Nat.lt_of_le_of_lt (List.length_filter_le ..) (activeRoom source)
  obtain ⟨live, atRow⟩ := active_source source
  have nonzero (i : Fin kept.length) : kept[i].1 ≠ 0 :=
    live _ (List.mem_filter.mp (List.getElem_mem (l := kept) i.isLt)).1
  have fields (i : Fin kept.length) :
      (cell? src r.head.v.format (r.words src) (r.frame src) (r.head.field i .tag) kept[i].1).isSome ∧
      (cell? src r.head.v.format (r.words src) (r.frame src) (r.head.field i .value) kept[i].2).isSome := by
    have member : (kept[i],i.val) ∈ kept.zipIdx := List.mk_mem_zipIdx_iff_getElem?.2 (getElem?_pos ..)
    have orig := (List.mem_filter.mp (List.getElem_mem (l := kept) i.isLt)).1
    obtain ⟨j,hj,eq⟩ := List.getElem_of_mem orig
    have atj : r.head.row src j = kept[i] := by simpa [eq] using atRow ⟨j,hj⟩
    constructor
    · apply cellFound
      · apply List.mem_append_left; exact List.mem_flatMap.mpr ⟨_,member,by simp⟩
      · rw [← atj]
        simpa only [Header.row,fieldWidth _ _ _ (Or.inl rfl)] using
          scalarBound r.head.v.format src (r.head.field j .tag)
    · apply cellFound
      · apply List.mem_append_left; exact List.mem_flatMap.mpr ⟨_,member,by simp⟩
      · rw [← atj]
        simpa only [Header.row,fieldWidth _ _ _ (Or.inr rfl)] using
          scalarBound r.head.v.format src (r.head.field j .value)
  have stop := cellFound r src (r.head.field kept.length .tag) 0
    (List.mem_append_right _ (by simp [kept])) (Nat.pow_pos (by decide))
  have tags := fun i => (fields i).1
  have vals := fun i => (fields i).2
  change (prefix? src (r.words src) (r.frame src) r.head kept).isSome = true
  unfold prefix?
  rw [dif_pos room,dif_pos nonzero,dif_pos tags,dif_pos vals]
  cases h : cell? src r.head.v.format (r.words src) (r.frame src) (r.head.field kept.length .tag) 0
  · simp [h] at stop
  · rfl

/-- The numeric license is the only remaining admission test once the original
read succeeds. The result equation includes the exact refusal diagnostic. -/
theorem plan_output (r : RuntimePathStop.Read) (reading : read src = .ok r)
    (rows : r.head.rows src = .ok r.rows) :
    (planAt src r reading).map Plan.output =
      (if Licensed src (r.words src) (r.frame src) then .ok (emit src (r.words src))
       else .error "path stop conflicts with an elected source read") := by
  have success := prefix_from_rows src r rows
  unfold planAt
  split <;> rename_i lic
  ·
    split
    · rfl
    · rename_i missed
      simp [missed] at success
  · rfl

end Patchelf.Elf.ClassView.RuntimePathStop
#print axioms Patchelf.Elf.ClassView.RuntimePathStop.plan_output
