import GeneratedPrefix
import RuntimeStopProof
namespace Patchelf.Elf.ClassView.RuntimePathStop
open StoredNeeded StoredRunpath

/-- Both declarations read the original file and apply the same byte license.
The old planner's failure to find a stop is unreachable on an original read. -/
theorem scanned_eq_remove (src : ByteArray) : scannedRemoval src = remove src := by
  unfold scannedRemoval remove
  split
  · rename_i err reading
    conv => rhs; rw [reading]
    rfl
  · rename_i r reading
    conv => rhs; rw [reading]
    change (if r.rows.all DynamicRows.retained then _ else _) = (if r.rows.all DynamicRows.retained then _ else _)
    split
    · rfl
    · have result := plan_output r reading (read_parts reading).2.1
      cases run : planAt src r reading <;> simpa only [run,Except.map] using result

end Patchelf.Elf.ClassView.RuntimePathStop
#print axioms Patchelf.Elf.ClassView.RuntimePathStop.scanned_eq_remove
