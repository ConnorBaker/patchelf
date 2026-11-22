namespace FileByte

abbrev Bytes := Array UInt8
def starts (file key : Bytes) := List.range (file.size+1-key.size)
def window (file key : Bytes) (s : Nat) :=
  (List.range key.size).all fun j => file[s+j]? == key[j]?
def contains (file key : Bytes) := (starts file key).any (window file key)
def bytes := (List.finRange UInt8.size).map UInt8.ofFin

def direct (file key : Bytes) (i : Fin file.size) (old mask : UInt8) :=
  bytes.find? fun b => (b &&& mask == old &&& mask) && !contains (file.set i b) key

/-- If all fixed positions in a window match, its remaining byte is forbidden.
    A completed disjoint match rules out every value. -/
def restrictions (file key : Bytes) (i : Nat) : List (Option UInt8) :=
  (starts file key).filterMap fun s =>
    if (List.range key.size).all (fun j => i == s+j || file[s+j]? == key[j]?) then
      some (if s ≤ i then key[i-s]? else none)
    else none

def forbids (b : UInt8) (keyByte : Option UInt8) := keyByte.elim true (· == b)
def solve (file key : Bytes) (i : Fin file.size) (old mask : UInt8) :=
  let banned := restrictions file key i
  bytes.find? fun b => (b &&& mask == old &&& mask) && !banned.any (forbids b)

private theorem atWindow (file key : Bytes) (i : Fin file.size) (s : Nat) (b : UInt8) :
    window (file.set i b) key s = true ↔
    ((List.range key.size).all (fun j => i.val == s+j || file[s+j]? == key[j]?)) = true ∧
    forbids b (if s ≤ i.val then key[i.val-s]? else none) = true := by
  simp only [window,List.all_eq_true,List.mem_range,Array.getElem?_set,beq_iff_eq,Bool.or_eq_true]
  constructor
  · intro h
    refine ⟨fun j hj => ?_,?_⟩
    · by_cases eq : i.val = s+j
      · exact Or.inl eq
      · exact Or.inr (by simpa [eq] using h j hj)
    · by_cases lo : s ≤ i.val
      · by_cases hi : i.val-s < key.size
        · have q := h (i.val-s) hi
          simp [lo,hi,forbids]
          exact Eq.symm (by simpa [hi,Nat.add_sub_of_le lo] using q)
        · simp [lo,hi,forbids]
      · simp [lo,forbids]
  · rintro ⟨fixed,atSite⟩ j hj
    by_cases eq : i.val = s+j
    · have lo : s ≤ i.val := by omega
      have sub : i.val-s = j := by omega
      simp [eq,hj]
      exact Eq.symm (by simpa [lo,sub,hj,forbids] using atSite)
    · simpa [eq] using (fixed j hj).resolve_left eq

theorem exactRestrictions (file key : Bytes) (i : Fin file.size) (b : UInt8) :
    (restrictions file key i).any (forbids b) = contains (file.set i b) key := by
  apply Bool.eq_iff_iff.mpr
  simp only [contains,restrictions,List.any_eq_true,List.mem_filterMap,starts,Array.size_set]
  constructor
  · rintro ⟨x,⟨s,hs,hx⟩,bad⟩
    split at hx
    next h => cases hx; exact ⟨s,hs,(atWindow _ _ _ _ _).2 ⟨h,bad⟩⟩
    next => contradiction
  · rintro ⟨s,hs,h⟩
    obtain ⟨fixed,bad⟩ := (atWindow _ _ _ _ _).1 h
    exact ⟨_,⟨s,hs,by rw [if_pos fixed]⟩,bad⟩

theorem sameChoice (file key : Bytes) (i : Fin file.size) (old mask : UInt8) :
    solve file key i old mask = direct file key i old mask := by simp [solve,direct,exactRestrictions]

theorem admitted (file key : Bytes) (i : Fin file.size) (old mask b : UInt8)
    (h : solve file key i old mask = some b) :
    b &&& mask = old &&& mask ∧ contains (file.set i b) key = false := by
  rw [sameChoice] at h
  simpa [direct] using List.find?_some h

theorem complete (file key : Bytes) (i : Fin file.size) (old mask : UInt8) :
    (solve file key i old mask).isSome = true ↔
      ∃ b : UInt8, b &&& mask = old &&& mask ∧ contains (file.set i b) key = false := by
  simp only [sameChoice,direct,List.isSome_find?,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true']
  constructor
  · rintro ⟨b,_,ok⟩; exact ⟨b,ok⟩
  · rintro ⟨b,ok⟩
    exact ⟨b,List.mem_map.mpr ⟨b.toFin,List.mem_finRange _,rfl⟩,ok⟩

end FileByte
#print axioms FileByte.complete
