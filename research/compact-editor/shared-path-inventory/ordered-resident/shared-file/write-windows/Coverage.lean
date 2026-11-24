import OlderRemoves
open Editor Header Dynamic FileReading Wheel
open private image from Editor.Dynamic
open private Comparison.image_complete from Inclusion
namespace Comparison

private theorem id (x : Option α) : Includes x x := fun _ h => h
private theorem both {a b : Option α} {f g : α → Option β}
    (ha : Includes a b) (rest : ∀ x, Includes (f x) (g x)) : Includes (a >>= f) (b >>= g) := by
  intro y h
  cases e : a with
  | none => simp [e] at h
  | some x => simpa [ha x e] using rest x y (by simpa [e] using h)
theorem predictedInclusion (src ws) : Includes (BeforeWheel.predicted src ws) (Wheel.predicted src ws) :=
  fun ⟨_,h⟩ _ => Comparison.image_complete h

attribute [local irreducible] verified Wheel.acquire BeforeWheel.predicted Wheel.predicted
  Fit.BeforeNamed.project Fit.Named.project Fit.referencesAt
theorem removeRetains (src : ByteArray) : Includes (EarlierRemoval.retained src) (PathRemoval.retained src) := by
  unfold EarlierRemoval.retained PathRemoval.retained
  repeat' first
    | exact id _
    | (apply both; exact id _)
      intro x
      cases x
      try dsimp only
  apply both (predictedInclusion _ _)
  intro x
  cases x
  dsimp only
  repeat' first
    | exact id _
    | (apply both; first | exact id _ | apply namedInclusion)
      intro x
      cases x
      try dsimp only

theorem removeFile (src : ByteArray) :
    Includes ((EarlierRemoval.construct src).map fun p => ⟨p, PathRemoval.write p⟩) (PathRemoval.fromOriginal src) := by
  intro v h
  cases p : EarlierRemoval.retained src with
  | none => simp [EarlierRemoval.construct,p] at h
  | some w =>
    have eq := removeRetains src w p
    simpa [PathRemoval.fromOriginal,PathRemoval.construct,eq] using (show _ from (by simpa [EarlierRemoval.construct,p] using h))
end Comparison
