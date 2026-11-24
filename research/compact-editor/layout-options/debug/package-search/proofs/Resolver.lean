import Prior
import Batteries.Lean.LawfulMonad
import Std.Data.TreeMap.Lemmas
open Editor.ResolutionSearch
section
variable [Monad m] [LawfulMonad m] (hint readable : ByteArray → m Bool) (names : List (Nat × ByteArray))

theorem resolve_silent : resolve hint readable names (some (fun _ => pure ())) = resolve hint readable names none := by
  simp [resolve]

theorem resolve_previous : resolve hint readable names none = Previous.resolve hint readable names := by
  simp only [resolve,Previous.resolve]
  split
  · rfl
  · simp only [pure_bind]
    congr 1
    funext cache
    split
    · rfl
    · simp [Std.TreeMap.foldlM_eq_foldlM_toList,Std.TreeMap.foldl_eq_foldl_toList]
end

theorem descriptor_previous (names : List (Nat × ByteArray)) :
    descriptor names = Previous.resolve searchHint readableFile names :=
  resolve_previous searchHint readableFile names
#print axioms resolve_previous
#print axioms resolve_silent
#print axioms descriptor_previous
