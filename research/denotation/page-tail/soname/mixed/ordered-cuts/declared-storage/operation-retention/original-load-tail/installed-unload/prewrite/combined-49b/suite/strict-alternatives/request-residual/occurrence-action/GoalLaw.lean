import CountedLaw
import OriginalGoal
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
namespace Patchelf.CLI.PathOccurrences

private theorem maps {xs : Array α} (f : α → Except ε β) (g : β → γ) :
    xs.mapM (fun a => g <$> f a) = Array.map g <$> xs.mapM f := by
  have go (as : List α) : as.mapM (fun a => g <$> f a) = List.map g <$> as.mapM f := by
    induction as with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.mapM_cons,ih]
      cases h : f x <;> cases ht : xs.mapM f <;>
        simp [Functor.map,Except.map,bind,Except.bind,pure,Except.pure]
  rcases xs with ⟨as⟩
  simp [go,Functor.map_map]

theorem goal_same (src : ByteArray) (s : PathNameSource) (raw : ByteArray) (force : Bool) :
    goal src s raw force = originalGoal src s raw force := by
  unfold goal originalGoal issue
  simp only [← role_same]
  by_cases h : multiple s <;> simp [h,roleGoal,maps,Functor.map_map,bind_pure_comp]

theorem counted_same (src : ByteArray) (s t : PathNameSource) (raw : ByteArray) (force : Bool) :
    checkCounted src s t raw force = originalCheckCounted src s t raw force := by
  simp only [checkCounted,countedAt,originalCheckCounted,role_same]

#print axioms typed_same
#print axioms role_same
#print axioms goal_same
#print axioms counted_same
#print axioms issued_counted
