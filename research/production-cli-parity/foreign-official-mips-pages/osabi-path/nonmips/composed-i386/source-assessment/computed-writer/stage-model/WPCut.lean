import StageModel
import Std.Do
open Patchelf Elf ClassView StoredNeeded Std.Do
namespace PoolAppend

theorem Stage.cut (o : Source src text) (s : Stage o page tab sz stop tag)
    (k : Nat × ByteArray → Except String α) :
    (o.literalStage page tab sz stop tag >>= k) = k (s.delta,(s.model o).out) := by
  rw [s.realizesModel o]; rfl

theorem Stage.wpCut (o : Source src text) (s : Stage o page tab sz stop tag)
    (k : Nat × ByteArray → Except String α) (Q : PostCond α (.except String .pure)) :
    wp⟦o.literalStage page tab sz stop tag >>= k⟧ Q =
      wp⟦k (s.delta,(s.model o).out)⟧ Q := by
  rw [Std.Do.WP.bind, s.realizesModel o]
  rfl

/-- Weakest preconditions can recover the same full Except equality. -/
theorem Stage.cutViaWP (o : Source src text) (s : Stage o page tab sz stop tag)
    (k : Nat × ByteArray → Except String α) :
    (o.literalStage page tab sz stop tag >>= k) = k (s.delta,(s.model o).out) := by
  apply Except.of_wp_eq rfl (fun x => x = k (s.delta,(s.model o).out))
  rw [s.wpCut o k]
  cases k (s.delta,(s.model o).out) <;> exact fun _ => rfl

example : (⊢ₛ wp⟦(.error "reject" : Except String Nat)⟧
    post⟨fun a => ⌜a=0⌝,fun _ => ⌜True⌝⟩) := fun _ => trivial

example : ¬(⊢ₛ wp⟦(.error "reject" : Except String Nat)⟧
    post⟨fun a => ⌜a=0⌝,fun _ => ⌜False⌝⟩) := fun h => h trivial
end PoolAppend
