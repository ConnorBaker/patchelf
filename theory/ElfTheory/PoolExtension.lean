import ElfTheory.Indirect

namespace ElfTheory.Indirect

/-- Every successful old index keeps its spelling. -/
abbrev Retains (old out : ByteArray) := ∀ i x, spelling old i = some x → spelling out i = some x

private abbrev Prefix (a b : ByteArray) := List.IsPrefix a.data.toList b.data.toList

private theorem of_prefix (h : Prefix a b) : Retains a b := by
  obtain ⟨tail,eq⟩ := h
  have h : a ++ tail.toByteArray = b := by
    apply ByteArray.ext
    exact Array.toList_inj.mp (by simpa using eq)
  subst b
  intro i x hx
  cases old : Editor.StringPool.lookup a i with
  | error e => simp [spelling,old,Except.toOption] at hx
  | ok v => simpa [spelling,Editor.StringPool.retained _ _ old,old,Except.toOption] using hx

private theorem prefix_of_retains {p b : ByteArray} (h : Retains (p.push 0) b) : Prefix (p.push 0) b := by
  apply List.prefix_iff_getElem?.mpr
  intro i hi
  have hi' : i < (p.push 0).size := by simpa using hi
  simpa only [Array.getElem?_toList, Array.getElem_toList, getElem?_pos (p.push 0) i hi',
    getElem?_def, Array.length_toList, ByteArray.size_data, ByteArray.getElem_eq_getElem_data]
    using bytes_of_all_spellings p b h i hi'

/-- Shortest table containing both original tables at index zero, when possible. -/
def commonPrefix? (a b : ByteArray) : Option ByteArray :=
  if a.data.isPrefixOf b.data then some b else if b.data.isPrefixOf a.data then some a else none

private theorem test_prefix : a.data.isPrefixOf b.data = true ↔ Prefix a b := by
  rw [← Array.isPrefixOf_toList,List.isPrefixOf_iff_prefix]

private theorem common_least (choice : commonPrefix? a b = some p) :
    Prefix a p ∧ Prefix b p ∧ ∀ q, Prefix a q → Prefix b q → Prefix p q := by
  unfold commonPrefix? at choice
  split at choice
  · cases choice; exact ⟨test_prefix.mp ‹_›,List.prefix_rfl,fun _ _ h => h⟩
  · split at choice
    · cases choice; exact ⟨List.prefix_rfl,test_prefix.mp ‹_›,fun _ h _ => h⟩
    · contradiction

/-- Terminal NUL makes every in-range old index observable. -/
theorem commonPrefix?_isSome_iff (a b : ByteArray) :
    (commonPrefix? (a.push 0) (b.push 0)).isSome ↔
      ∃ out, Retains (a.push 0) out ∧ Retains (b.push 0) out := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp h
    have ⟨ha,hb,_⟩ := common_least hp
    exact ⟨p,of_prefix ha,of_prefix hb⟩
  · rintro ⟨out,ha,hb⟩
    rcases List.prefix_or_prefix_of_prefix (prefix_of_retains ha) (prefix_of_retains hb) with h | h
    · rw [commonPrefix?,ite_eq_left (test_prefix.mpr h)]; rfl
    · rw [commonPrefix?]; split <;> simp only [ite_eq_left (test_prefix.mpr h),Option.isSome_some]

/-- No table retaining both terminated sources is shorter than the computed table. -/
theorem commonPrefix_minimal {a b : ByteArray} (choice : commonPrefix? (a.push 0) (b.push 0) = some p)
    (left : Retains (a.push 0) out) (right : Retains (b.push 0) out) : p.size ≤ out.size :=
  (common_least choice).2.2 out (prefix_of_retains left) (prefix_of_retains right) |>.length_le

/-- Append a fresh occurrence after the shortest common retained prefix. -/
def appendCommon? (a b name : ByteArray) : Option (ByteArray × Nat) := do
  guard (0 ∉ name.data)
  let p ← commonPrefix? a b
  return (p ++ name.push 0, p.size)

theorem appendCommon_realizes (choice : commonPrefix? a b = some p) (clean : 0 ∉ name.data) :
    let out := p ++ name.push 0
    appendCommon? a b name = some (out,p.size) ∧ Retains a out ∧ Retains b out ∧
      spelling out p.size = some name := by
  have ⟨ha,hb,_⟩ := common_least choice
  have hp : Prefix p (p ++ name.push 0) := by simp [Prefix]
  exact ⟨by simp [appendCommon?, guard, clean, choice], of_prefix (ha.trans hp), of_prefix (hb.trans hp),
    congrArg Except.toOption (Editor.StringPool.allocated p name clean)⟩

end ElfTheory.Indirect
