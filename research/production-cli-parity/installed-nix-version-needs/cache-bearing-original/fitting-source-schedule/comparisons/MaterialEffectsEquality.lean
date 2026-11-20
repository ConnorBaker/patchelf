import PriorMaterialEffects
import SharedEffects
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI
open ResolutionCache ResolutionCache.Phases OriginalComparison.ForceCLI
namespace SlotComparison
theorem image_eq (src text : ByteArray) (opts : Options)
    (use : {e : ElfFile} → (a : Ready src e) → (f : OriginalComparison.Source opts src text e) →
      let ws := f.words ++ a.x.val
      Licensed src ws [] → (v : View) → view (emit src ws) = .ok v →
      (t : PathNameSource) → pathNameSource (emit src ws) = .ok (some t) → Except String α) :
    Image.withImage src text opts use = SourcePlanImage.withImage src text opts use := by
  unfold Image.withImage SourcePlanImage.withImage
  simp only [qualify_eq]
  rfl

private theorem marked_ok {res : Except String α} {a : α} (h : res = .ok a) :
    marked res = .ok ⟨a,h⟩ := by subst res; rfl
private theorem bindOk (a : α) (f : α → Except String β) : (Except.ok a >>= f) = f a := rfl
attribute [local irreducible] pathNameSource SourcePlanImage.withImage Image.withImage CacheObject.sourcePlan MappedPathSet.initialObjectsAt Relocations.observed
theorem effects_eq (src text : ByteArray) (dest : String) :
    Image.effects src text dest = SourcePlanImage.effects src text dest := by
  unfold Image.effects SourcePlanImage.effects
  rw [image_eq]
  congr 1
  funext e a f ok v viewOut t fresh
  dsimp only
  rw [marked_ok f.slot.source.property, bindOk]
end SlotComparison
#print axioms SlotComparison.effects_eq
