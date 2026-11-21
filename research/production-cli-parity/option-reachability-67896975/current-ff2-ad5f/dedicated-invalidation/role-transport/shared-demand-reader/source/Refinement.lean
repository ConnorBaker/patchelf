import Traverse
open Patchelf Elf ClassView StoredNeeded MappedRequirements
namespace Patchelf.Elf.MappedRequirements.Trial
def Preserves (a b : Except String α) := ∀ x, a=.ok x → b=.ok x
theorem same (a : Except String α) : Preserves a a := fun _ h => h
theorem seq {a b : Except String α} {f g : α → Except String β}
    (h : Preserves a b) (k : ∀ x, Preserves (f x) (g x)) : Preserves (a >>= f) (b >>= g) := by
  intro y ok
  cases ha : a with
  | error => simp [ha,bind,Except.bind] at ok
  | ok x => simpa [h x ha,bind,Except.bind] using k x y (by simpa [ha,bind,Except.bind] using ok)
theorem listLoop (xs : List α) (init : β) {f g : α → β → Except String (ForInStep β)}
    (h : ∀ x b, Preserves (f x b) (g x b)) : Preserves (forIn xs init f) (forIn xs init g) := by
  induction xs generalizing init with
  | nil => exact same _
  | cons a xs ih =>
    rw [List.forIn_cons,List.forIn_cons]
    apply seq (h _ _)
    rintro (y|y)
    · exact same _
    · exact ih _
theorem auxiliaryRefines (f : Format) (p : StringTable) (a b : Nat → Except String ByteArray)
    (h : ∀ va,Preserves (a va) (b va)) (va n) : Preserves (auxiliaryWith f a p va n) (auxiliaryWith f b p va n) := by
  unfold auxiliaryWith
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  apply seq
  · apply listLoop; rintro i ⟨va,as,rs⟩
    apply seq (same _); intro
    apply seq (h _); intro
    exact same _
  · intro; exact same _
theorem demandRefines (f : Format) (size : Nat) (p : StringTable) (a b : Nat → Except String ByteArray)
    (h : ∀ va,Preserves (a va) (b va)) (start) : Preserves (demandWith f size a p start) (demandWith f size b p start) := by
  unfold demandWith
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  apply seq
  · apply listLoop; intro i state
    dsimp only
    apply seq (same _); intro
    apply seq (h _); intro raw
    dsimp only; split
    · apply seq (same _); rintro ⟨rev,count⟩
      apply seq (auxiliaryRefines _ _ _ _ h _ _); intro
      exact same _
    · exact same _
  · intro; exact same _
#print axioms demandRefines
end Patchelf.Elf.MappedRequirements.Trial
