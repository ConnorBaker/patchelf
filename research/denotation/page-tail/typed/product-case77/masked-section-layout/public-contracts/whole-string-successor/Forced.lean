import Former
open Patchelf Elf CLI ClassView
namespace Forced
attribute [local irreducible] Adapter.ofElfFile Adapter.toElfFile MappedPathSet.check
  MappedPathSet.cleanup MappedPathSet.supported PathOccurrences.check ResolutionCache.cacheOwner
  ResolutionCache.prepareEdit parse validateImageSections FileTrailer.restore replacePathAt pathNameSource
  ClassView.MappedPathSet.objectProtectionAt MappedPathSet.ownedSectionSymbols prepLayoutForEncodeWith
  keepsPathSuffix
theorem forcedMove (place : PathNameSource → Except String ByteArray) :
    BeforePool.moveOrdinaryPoolUsing src e raw place grow =
      moveOrdinaryPoolUsing src e raw place grow true := by
  unfold BeforePool.moveOrdinaryPoolUsing moveOrdinaryPoolUsing
  rfl

theorem factored :
    BeforePool.placedPathPool opts src e s raw = (do
      let view ← (Adapter.ofElfFile e).mapError reprStr
      placedStringPool opts src e (Adapter.toElfFile e (replacePathAt view true raw none)) s) := by
  unfold BeforePool.placedPathPool placedStringPool
  rfl

theorem noNamed (original : (e.findIdxByName ResolutionCache.sectionName.toUTF8).isNone = true) :
    BeforePool.separateOrdinaryPool opts src e raw = separateOrdinaryPool opts src e raw := by
  unfold BeforePool.separateOrdinaryPool separateOrdinaryPool
  simp only [original,if_true]
  rw [forcedMove]
  simp only [factored]
end Forced
