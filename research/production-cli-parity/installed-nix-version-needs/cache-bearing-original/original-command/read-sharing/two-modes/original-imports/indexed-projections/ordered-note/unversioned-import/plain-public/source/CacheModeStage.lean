import FitPlanSource
import CheckedFit
import CacheModeOutput
import FittingRelocations
import SourceAcquisition
open Patchelf Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases ResolutionCache.Projection
open OriginalComparison.ForceCLI
namespace CacheFitImage.TwoMode

def slotStage (force : Bool) (src text : ByteArray) (dest : String) (a : Ready src e) (next : ParsedElf)
    (parsed : parse (emit src a.x.val)=.ok next)
    (oldPhase : (plan : OriginalComparison.Source (options dest false force) (emit src a.x.val) text next.elf) →
      Except String (PLift (∀ debug, Patchelf.CLI.flagPathResult (options dest debug force)
        (cachedState (emit src a.x.val) next (.common (kept a.after))) text = .ok (.bytes (emit (emit src a.x.val) plan.words))))) :
    Except String ((f : Stage force (emit src a.x.val) text dest next) × PLift (∀ debug,
      Patchelf.CLI.flagPathResult (options dest debug force) (cachedState (emit src a.x.val) next (.common (kept a.after))) text =
      .ok (.bytes (emit (emit src a.x.val) f.words)))) := do
  let opts := options dest false force
  let ⟨roles,fresh,_⟩ ← CacheRoles.acquireSource a
  let plan ← fitSource opts src text a.x.val a.valid next.elf roles fresh
  let ⟨h,validation⟩ ← checkedFit opts src text a.x.val a.valid a.enough next parsed plan
  let ⟨rel⟩ ← fittingRelocations src a plan.words
  let ⟨change⟩ ← Research.Soname.demand (∃ p∈plan.words, window src a.x.val p.1 ≠ p.2) "no changed original fitting field"
  have diff : emit src a.x.val ≠ emit (emit src a.x.val) plan.words := by
    intro same
    obtain ⟨p,member,ne⟩ := change
    exact ne ((window_eq a.valid p.1).symm.trans (same ▸ emit_word plan.license member))
  let proof ← oldPhase plan
  return ⟨⟨plan.words,h,validation,diff,rel⟩,proof⟩
end CacheFitImage.TwoMode
