import SourceRefs
import Patchelf.Elf.ClassPathSlot
open Patchelf Elf ClassView Fields
namespace Fields.VersionGrowth
def Preserves (a b : Except String α) := ∀ x, a=.ok x → b=.ok x
theorem same (a : Except String α) : Preserves a a := fun _ h => h
theorem seq {a b : Except String α} {k l : α → Except String β}
    (first : Preserves a b) (rest : ∀ x, Preserves (k x) (l x)) :
    Preserves (a >>= k) (b >>= l) := by
  intro x hit
  cases h : a with
  | error msg => simp [h,bind,Except.bind] at hit
  | ok y =>
    have hb := first _ h
    simpa only [hb,bind,Except.bind] using rest y x (by simpa only [h,bind,Except.bind] using hit)
theorem listLoop (xs : List α) (init : β)
    {k l : α → β → Except String (ForInStep β)} (step : ∀ a b, Preserves (k a b) (l a b)) :
    Preserves (forIn xs init k) (forIn xs init l) := by
  induction xs generalizing init with
  | nil => exact same _
  | cons a xs ih =>
    rw [List.forIn_cons,List.forIn_cons]
    apply seq (step _ _)
    rintro (b|b)
    · exact same _
    · exact ih _
theorem loop (r : Std.Legacy.Range) (init : β) {k l : Nat → β → Except String (ForInStep β)}
    (step : ∀ i b, Preserves (k i b) (l i b)) : Preserves (forIn r init k) (forIn r init l) := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  exact listLoop _ _ step
end Fields.VersionGrowth
