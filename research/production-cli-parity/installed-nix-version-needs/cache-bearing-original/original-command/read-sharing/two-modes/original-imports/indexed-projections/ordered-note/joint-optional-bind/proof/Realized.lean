import JointVariant
import CacheModeQualified
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open Patchelf.Elf ClassView
namespace CacheFitImage
theorem eStep : @stepFrom = @stepFromNew := rfl

theorem eWorld : @worldFrom = @worldFromNew := by
  unfold worldFrom worldFromNew
  rw [eStep] <;> rfl
theorem eSpans : @versionSpans = @versionSpansNew := by
  unfold versionSpans versionSpansNew
  rw [eWorld] <;> rfl
theorem eFit : @fitSource = @fitVariant := by
  unfold fitSource fitVariant
  rw [eSpans] <;> rfl
namespace TwoMode
theorem eStage : @stageFrom = @stageVariant := by
  unfold stageFrom stageVariant
  rw [eFit] <;> rfl
theorem eAction : @actionSource = @actionVariant := by
  unfold actionSource actionVariant
  rw [eStage] <;> rfl
open Patchelf.Elf StoredNeeded ResolutionCache.Phases in
attribute [local irreducible] Patchelf.Elf.parse pathNameSource sourceReady actionVariant
  Patchelf.CLI.commandSectionNames typedReadSource in
theorem eLicense : @licensedBuild = @licensedVariant := by
  funext force producer src text dest files
  unfold licensedBuild licensedVariant
  rw [eAction] <;> rfl
theorem ePair : @withPair = @jointWithPair := by
  unfold withPair jointWithPair
  rw [eLicense] <;> rfl
set_option maxHeartbeats 600000 in
theorem selected_is_compared (force : Bool) (src : ByteArray) (text dest file : String) :
  originalSet force src text dest file =
    jointWithPair force (actualPhase force) src text dest file (fun q valid v h => sourceModePairAt q valid v h) := by
  unfold originalSet qualifyCommand
  rw [ePair] <;> rfl
end TwoMode
end CacheFitImage
#print axioms CacheFitImage.TwoMode.selected_is_compared
