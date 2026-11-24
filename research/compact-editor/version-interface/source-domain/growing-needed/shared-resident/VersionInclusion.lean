import WheelOperands
import NeededOperands
open Editor Header Dynamic Acquisition FileReading
open private Image Image.operandTable Image.versionOperandsAt versionOperands from Editor.Dynamic
section
open private held from NeededOperands
abbrev LegacyHeld {α : Type} (src : ByteArray) (ws : Writes) (q : Reading α) := held src ws q
end
section
open private held from WheelOperands
theorem equalHeld {α : Type} (src : ByteArray) (ws : Writes) (q : Reading α) :
    held src ws q = LegacyHeld src ws q := rfl
end
open private held from NeededOperands
namespace Wheel

private theorem sharedBind (a : Option α) (f : α → Option β) (g : α → Option γ)
    (same : ∀ x, (f x).isSome → (g x).isSome) :
    (a >>= f).isSome → (a >>= g).isSome := by
  cases a with
  | none => simp
  | some x => exact same x

private theorem fromGuard (a : Option α) (f : α → Option β) (p : Prop) (h : ∀ _ : α, p) :
    (a >>= f).isSome → p := by
  cases a with
  | none => simp
  | some x => exact fun _ => h x

theorem oldVersion (src : ByteArray) (ws : Writes) (v : Image) (head : ByteArray) (n kind ptr num : Nat) :
    (PackageOperands.mappedVersion src ws v head n kind ptr num).isSome →
    (versions src ws v head kind ptr num).isSome := by
  unfold PackageOperands.mappedVersion versions
  simp only [equalHeld,LegacyHeld]
  dsimp only [acquire,eval]
  cases hh : held src ws (Image.operandTable v head (format head) kind ptr num) with
  | none => simp [bind,Option.bind]
  | some h =>
    rcases h with ⟨c,h₁,h₂⟩
    cases c with
    | none => simp [bind,Option.bind,pure]
    | some p =>
      rcases p with ⟨sec,k⟩
      dsimp only [bind,Option.bind]
      apply sharedBind
      rintro ⟨ss,source⟩
      apply sharedBind
      intro room
      apply sharedBind
      intro fits
      apply sharedBind
      intro safe
      apply fromGuard
      rintro ⟨values⟩
      have result := okOfSome values
      simp [witness_ok result,Except.toOption]
end Wheel
