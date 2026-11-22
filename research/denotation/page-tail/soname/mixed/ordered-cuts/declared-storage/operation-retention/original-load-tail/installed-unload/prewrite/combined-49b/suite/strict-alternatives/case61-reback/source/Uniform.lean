import Geometry
import Sim
open Patchelf.Elf Patchelf.Elf.ClassView
namespace Reback
private theorem sameIf (p : Prop) [Decidable p] (a b c d) (yes : p → Sim r a b) (no : ¬p → Sim r c d) :
    Sim r (if p then a else c) (if p then b else d) := by split <;> simp_all
theorem uniform (src raw : ByteArray) (force : Bool) (g : Geometry) (a : α) (b : β)
    (f : α → Schema → Nat → Slot → Nat → Except String α)
    (k : β → Schema → Nat → Slot → Nat → Except String β)
    (r : α → β → Prop) (base : r a b)
    (each : ∀ x y s p j n, r x y → Sim r (f x s p j n) (k y s p j n)) :
    Sim r (writeWith src raw force g a f) (writeWith src raw force g b k) := by
  cases g
  unfold writeWith
  dsimp only
  simp only [pure_bind]
  repeat' first
    | assumption
    | apply each
    | apply simForArray
    | apply simForList
    | apply simPure
    | apply simBind (r := r)
    | apply sameIf
    | intro h
end Reback
