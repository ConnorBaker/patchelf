import Patchelf.Elf.ClassCacheNotes

namespace Patchelf.Elf.ClassView.NoteSelectors

theorem worlds_eq (v : View) (p q : Nat → Slot → Nat) (use : ProgramTableUse)
    (same : ∀ i ∈ List.range v.segments.size, p i = q i) :
    phtWorlds v p use = phtWorlds v q use := by
  simp only [phtWorlds, List.map_congr_left same]

private theorem forIn_eq (xs : List α) (a : β) (f g : α → β → Except String (ForInStep β))
    (same : ∀ i ∈ xs, ∀ acc, f i acc = g i acc) : forIn xs a f = forIn xs a g := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons]
    rw [same x (by simp)]
    congr 1
    funext s
    cases s with
    | done => rfl
    | yield a => exact ih a (fun x h => same x (by simp [h]))

theorem areas_eq (v : View) (size : Nat) (p q : Nat → Slot → Nat) (worlds : List (List LoadPages))
    (same : ∀ i ∈ List.range v.segments.size, p i = q i) :
    noteAreasIn v size p worlds = noteAreasIn v size q worlds := by
  simp [noteAreasIn]
  apply forIn_eq
  intro i hi acc
  have h := same i (by simpa using hi)
  rw [h]
  have covered : (∃ x, x < v.segments.size ∧ (p x .kind = 1 ∧ p x .address ≤ q i .address) ∧
        q i .address + q i .memorySize ≤ p x .address + p x .memorySize) ↔
      (∃ x, x < v.segments.size ∧ (q x .kind = 1 ∧ q x .address ≤ q i .address) ∧
        q i .address + q i .memorySize ≤ q x .address + q x .memorySize) := by
    constructor <;> rintro ⟨x,hx,rest⟩ <;> exact ⟨x,hx,by simpa only [same x (List.mem_range.mpr hx)] using rest⟩
  simp only [covered]

end Patchelf.Elf.ClassView.NoteSelectors
