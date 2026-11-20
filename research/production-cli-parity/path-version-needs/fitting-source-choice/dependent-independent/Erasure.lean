import Patchelf.Elf.MappedPathSet
namespace Independent
def beforeCap (first last : Nat) (p : Nat → Bool) := Id.run do
  for i in [first:last] do
    if p i then return i
  return last
def checkedCap (size last : Nat) (p : Nat → Bool) :
    {k : Nat // k ≤ last ∧ (size ≤ last → size ≤ k)} := if size ≤ last then Id.run do
  for hi : i in [size+1:last] do
    if p i then return ⟨i,Nat.le_of_lt hi.2.1,fun _ => Nat.le_trans (Nat.le_succ _) hi.1⟩
  return ⟨last,Nat.le_refl _,id⟩
  else ⟨last,Nat.le_refl _,id⟩
private def listOld (xs : List Nat) (last : Nat) (p : Nat → Bool) := Id.run do
  for i in xs do
    if p i then return i
  return last

private def listNew {P : Nat → Prop} (xs : List Nat) (last : Nat) (p : Nat → Bool)
    (valid : ∀ i ∈ xs, P i) (fallback : P last) : {i // P i} := Id.run do
  for h : i in xs do
    if p i then return ⟨i,valid i h⟩
  return ⟨last,fallback⟩

private theorem list_eq {P : Nat → Prop} (xs : List Nat) (last : Nat) (p : Nat → Bool)
    (valid : ∀ i ∈ xs, P i) (fallback : P last) :
    (listNew xs last p valid fallback).val = listOld xs last p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold listNew listOld at ih ⊢
    simp only [List.forIn'_cons, List.forIn_cons]
    cases p x <;> simp <;> exact ih _

theorem cap_eq (size last : Nat) (p : Nat → Bool) :
    (checkedCap size last p).val = if size ≤ last then beforeCap (size+1) last p else last := by
  unfold checkedCap
  split <;> rename_i h
  · unfold beforeCap
    rw [Std.Legacy.Range.forIn'_eq_forIn'_range', Std.Legacy.Range.forIn_eq_forIn_range']
    let xs := List.range' (size+1) [size+1:last].size
    have valid (i : Nat) (mem : i ∈ xs) : i ≤ last ∧ (size ≤ last → size ≤ i) := by
      simp only [xs, List.mem_range'_1, Std.Legacy.Range.size] at mem
      dsimp at mem
      omega
    apply Eq.trans (b := (listNew xs last p valid ⟨Nat.le_refl _,id⟩).val)
    · unfold listNew
      dsimp only
      congr 4
      funext r
      cases r.fst <;> rfl
    · rw [list_eq]
      rfl
  · rfl
#print axioms cap_eq
end Independent
