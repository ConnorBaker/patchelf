import FitVariant
open Patchelf Patchelf.CLI Patchelf.Elf ClassView StoredNeeded MappedPathSet
namespace CacheFitImage
theorem keepBind {x : Except ε α} {f g : α → Except ε β} {b : β} (h : (x >>= f) = .ok b)
    (k : ∀ a, f a = .ok b → g a = .ok b) : (x >>= g) = .ok b := by
  cases x with | error _ => cases h | ok a => exact k a h

theorem changeBind {x y : Except ε α} {f : α → Except ε β} {b : β} (h : (x >>= f) = .ok b)
    (k : ∀ a, x = .ok a → y = .ok a) : (y >>= f) = .ok b := by
  cases old : x with
  | error _ => simp [old,bind,Except.bind] at h
  | ok a => simpa only [k a old,bind,Except.bind] using (show f a = .ok b from by simpa only [old,bind,Except.bind] using h)

theorem fitVariant_prior (h : fitSource opts src text ws ok e t fresh = .ok result) :
    fitVariant opts src text ws ok e t fresh = .ok result := by
  unfold fitSource at h
  unfold fitVariant
  iterate 16 (apply keepBind h; intro x h; cases x; try dsimp only at h ⊢)
  apply changeBind h
  exact fun _ => versionSpans_prior
end CacheFitImage
#print axioms CacheFitImage.fitVariant_prior
