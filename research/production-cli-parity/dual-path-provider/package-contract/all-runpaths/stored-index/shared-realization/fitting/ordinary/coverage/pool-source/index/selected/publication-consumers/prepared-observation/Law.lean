import Values
import Joins
open Patchelf Patchelf.Elf Patchelf.CLI
namespace PreparedReview
private theorem bindPair (f : β → γ) (x : Except String α) (left : α → Except String γ) (right : α → Except String β)
    (h : ∀ a, left a = (right a).map f) : (x >>= left) = (x >>= right).map f := by
  cases x with
  | error _ => rfl
  | ok a => exact h a

private theorem itePair (f : β → γ) (p : Prop) [Decidable p] (l₁ l₂ : Except String γ) (r₁ r₂ : Except String β)
    (t : l₁ = r₁.map f) (e : l₂ = r₂.map f) : (if p then l₁ else l₂) = (if p then r₁ else r₂).map f := by
  split <;> assumption

theorem flag_equal (a : FlagArgs) (opts : Options) (path : System.FilePath)
    (src out : ByteArray) (goal : Option (List (Array (Nat × ByteArray)))) (enrolled : Nat → Bool) :
    prepareFlagFile a opts path src out goal enrolled =
      (flagBytes a opts src out goal enrolled).map (writeBytes a opts path src) := by
  unfold prepareFlagFile flagBytes
  repeat' first | splitJoin | (intro) | atPrevious | (atBind; apply bindPair) | (atIf; apply itePair) | caseDiscr
  all_goals rfl

end PreparedReview
