import CacheDirectoryModel
open Patchelf Elf ClassView
namespace CacheRemoval
private theorem forIn_congr {α β : Type} (xs : List α) (init : β)
    (f g : α→β→Except String (ForInStep β)) (same : ∀ x∈xs,∀ b,f x b=g x b) :
    forIn xs init f=forIn xs init g := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons,same x (by simp)]
    congr 1
    funext s
    cases s with
    | done b => rfl
    | yield b => exact ih b (fun y hy => same y (by simp [hy]))
private theorem range_congr {β : Type} (n : Nat) (init : β)
    (f g : Nat→β→Except String (ForInStep β)) (same : ∀ i<n,∀ b,f i b=g i b) :
    forIn [:n] init f=forIn [:n] init g := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  apply forIn_congr
  intro i hi b
  exact same i (by simpa using hi) b
private theorem any_congr {xs : List α} {p q : α→Bool} (same : ∀ x∈xs,p x=q x) : xs.any p=xs.any q := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.any_cons,same x (by simp),ih (fun y hy => same y (by simp [hy]))]
 theorem noteAreas_congr (v : View) (size : Nat) (p q : Nat→Slot→Nat) (worlds : List (List LoadPages))
    (same : ∀ i<v.segments.size,p i=q i) : noteAreasIn v size p worlds=noteAreasIn v size q worlds := by
  unfold noteAreasIn
  apply congrArg (fun x : Except String (List RuntimeNoteArea) => x >>= fun areas => pure areas.reverse)
  apply range_congr
  intro i hi acc
  rw [same i hi]
  have loads : (List.range v.segments.size).any (fun j => p j .kind == 1 && decide (p j .address ≤ q i .address) && decide (q i .address+q i .memorySize ≤ p j .address+p j .memorySize)) =
      (List.range v.segments.size).any (fun j => q j .kind == 1 && decide (q j .address ≤ q i .address) && decide (q i .address+q i .memorySize ≤ q j .address+q j .memorySize)) := by
    apply any_congr
    intro j hj
    rw [same j (List.mem_range.mp hj)]
  simp only [loads]
theorem runtimeAreas_congr (v : View) (size : Nat) (p q : Nat→Slot→Nat)
    (same : ∀ i<v.segments.size,p i=q i) : runtimeNoteAreas v size p=runtimeNoteAreas v size q := by
  have worlds : phtWorlds v p .both=phtWorlds v q .both := by
    unfold phtWorlds
    rw [List.map_congr_left (g:=q) (fun i hi => same i (List.mem_range.mp hi))]
  have pages : checkedPages v p=checkedPages v q := by unfold checkedPages; rw [worlds]
  unfold runtimeNoteAreas
  rw [pages]
  split
  · rfl
  · simp only [pure,Except.pure,bind,Except.bind]
    have eq : (fun layers => noteAreasIn v size p layers)=(fun layers => noteAreasIn v size q layers) := funext (fun layers => noteAreas_congr v size p q layers same)
    exact congrArg (fun k => (checkedPages v q).bind k) eq
end CacheRemoval
#print axioms CacheRemoval.noteAreas_congr

#print axioms CacheRemoval.runtimeAreas_congr
