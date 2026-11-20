import Patchelf.Elf.MappedPathSet
namespace VersionNameUse
private def listCap (xs : List Nat) (pred : Nat → Bool) (last : Nat) := Id.run do
  for i in xs do
    if pred i then return i
  return last
private theorem capList (xs : List Nat) (pred : Nat → Bool) (last : Nat) :
    listCap xs pred last = (xs.find? pred).getD last := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    unfold listCap at ih ⊢
    simp only [List.forIn_cons,List.find?]
    cases pred a <;> simp_all

def cap (lo last : Nat) (pred : Nat → Bool) := Id.run do
  for i in [lo:last] do
    if pred i then return i
  return last

theorem cap_le (lo last : Nat) (pred : Nat → Bool) : cap lo last pred ≤ last := by
  unfold cap
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  change listCap _ pred last ≤ last
  rw [capList]
  simp only [Std.Legacy.Range.size, Nat.div_one, Nat.add_sub_cancel] 
  cases h : (List.range' lo (last-lo)).find? pred with
  | none => exact Nat.le_refl _
  | some i =>
    have k := List.mem_of_find?_eq_some h
    simp only [List.mem_range'_1] at k
    change i ≤ last
    omega
theorem min_le_cap (lo last : Nat) (pred : Nat → Bool) : min lo last ≤ cap lo last pred := by
  unfold cap
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  change min lo last ≤ listCap _ pred last
  rw [capList]
  simp only [Std.Legacy.Range.size, Nat.div_one, Nat.add_sub_cancel] 
  cases h : (List.range' lo (last-lo)).find? pred with
  | none => exact Nat.min_le_right _ _
  | some i =>
    have k := List.mem_of_find?_eq_some h
    simp only [List.mem_range'_1] at k
    change min lo last ≤ i
    omega
end VersionNameUse
