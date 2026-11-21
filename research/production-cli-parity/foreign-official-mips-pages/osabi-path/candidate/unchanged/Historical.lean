import Prior
import Matchers
namespace Patchelf.CLI
theorem oldActionsBound : baselineActions = classActions := rfl
theorem oldFileBound : baselineFile = flagFile := by
  delta baselineFile flagFile
  rw [oldActionsBound]
  expand_matchers
  rfl
end Patchelf.CLI
