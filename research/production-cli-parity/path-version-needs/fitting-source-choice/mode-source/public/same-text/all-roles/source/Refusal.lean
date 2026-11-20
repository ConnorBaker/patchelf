import StoredDispatch
import FittingOccurrence
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.ClassView.MappedPathSet
open Patchelf.CLI Patchelf.Research.FreshPath
namespace OriginalComparison.Mixed
set_option linter.unusedSimpArgs false
attribute [local irreducible] pathNameSource MappedPathSet.normalize MappedPathSet.setMeaning PathVersionPlacement.repair
def diagnostic := "requested path or retained symbol/string meaning changed"

theorem rejectRead (src text : ByteArray) (s : PathNameSource) (seen : pathNameSource src = .ok (some s))
    (r : OccurrenceReady s text) (has : hasRequestRole s text = true)
    (mismatch : (normalize s.meaning == setMeaning s.meaning text true) = false) :
    MappedPathSet.check src s text true src = .error diagnostic ∧
    PathOccurrences.checkOrRepair src s text true src = .error diagnostic := by
  have elected : checkElected src s s text true src = .error diagnostic := by
    simp [checkElected,has,mismatch,need,diagnostic,bind,Except.bind,pure,Except.pure]
  constructor
  · simp [MappedPathSet.check,has,seen,elected,need,bind,Except.bind,pure,Except.pure]
  · have occurrence : PathOccurrences.check src s text true src = .error diagnostic := by
      simp only [PathOccurrences.check,seen,r.single,r.plain,r.visible,elected,bind,Except.bind, Bool.not_false, ↓reduceIte]
    obtain ⟨reason,noRepair⟩ := noSelfRepair seen (fun candidate => do
      let result ← PathOccurrences.check src s text true candidate
      need ((validateBytes result).isOk) "invalid version placement"
      return result)
    have failed : PathOccurrences.repairVersion src s text true src = .error reason := noRepair
    simp only [PathOccurrences.checkOrRepair,occurrence,failed]
end OriginalComparison.Mixed
