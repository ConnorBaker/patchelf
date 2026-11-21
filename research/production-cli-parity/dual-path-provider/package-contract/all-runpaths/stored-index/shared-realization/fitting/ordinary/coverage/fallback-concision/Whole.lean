import Arm
import Bridge

namespace Patchelf.CLI.FallbackComparison

theorem file : flagFile = proposed := by
  have h : oldTail = newTail := by
    funext a o p b f
    exact tails a o p b f
  rw [entry, selected, proposedEntry, h]

end Patchelf.CLI.FallbackComparison
#print axioms Patchelf.CLI.FallbackComparison.file
