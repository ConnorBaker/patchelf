import FitVariant
import CacheModeStage
import FitPlanSource
import CheckedFit
import CacheModeOutput
import FittingRelocations
import SourceAcquisition
open Patchelf Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases ResolutionCache.Projection
open OriginalComparison.ForceCLI
namespace CacheFitImage.TwoMode

def stageVariant (force : Bool) (src text : ByteArray) (dest : String) (a : Ready src e) (next : ParsedElf)
    (parsed : parse (emit src a.x.val)=.ok next) :
    Except String (Stage force (emit src a.x.val) text dest next) := do
  let opts := options dest false force
  let ⟨roles,fresh,_⟩ ← CacheRoles.acquireSource a
  let plan ← fitVariant opts src text a.x.val a.valid next.elf roles fresh
  let ⟨h,validation⟩ ← checkedFit opts src text a.x.val a.valid a.enough next parsed plan
  let ⟨rel⟩ ← fittingRelocations src a plan.words
  let ⟨change⟩ ← Research.Soname.demand (∃ p∈plan.words, window src a.x.val p.1 ≠ p.2) "no changed original fitting field"
  have diff : emit src a.x.val ≠ emit (emit src a.x.val) plan.words := by
    intro same
    obtain ⟨p,member,ne⟩ := change
    exact ne ((window_eq a.valid p.1).symm.trans (same ▸ emit_word plan.license member))
  return ⟨plan,h,validation,diff,rel⟩
end CacheFitImage.TwoMode
