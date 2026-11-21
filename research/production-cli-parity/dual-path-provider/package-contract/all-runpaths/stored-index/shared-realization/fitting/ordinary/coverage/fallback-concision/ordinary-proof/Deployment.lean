module
public import Proposed
@[expose] public section
namespace Patchelf.CLI.FallbackComparison

/-- The whole-file action proved equal on the predecessor is the actual deployed action here. -/
theorem deployed : proposed = Patchelf.CLI.flagFile := by
  unfold proposed Patchelf.CLI.flagFile
  rfl

end Patchelf.CLI.FallbackComparison
