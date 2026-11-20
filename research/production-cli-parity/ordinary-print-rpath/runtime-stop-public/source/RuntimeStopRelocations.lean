import PathScalarRecords
import RuntimeStopPayload
namespace Patchelf.Elf.ClassView.RuntimePathStop
open StoredNeeded Patchelf.Research.PathPublication

def relocationResources (reading : read src = .ok r) :=
  qualifyObserved r.head.v src (r.words src) (read_view reading)
    (some (r.rows.filter DynamicRows.retained).length)

theorem retains_relocations (reading : read src = .ok r) (q : (relocationResources reading).isOk = true) :
    retainRuntimeRelocations src (emit src (r.words src)) = .ok () := by
  cases e : relocationResources reading with
  | ok yes => exact yes.down.1
  | error why => simp [e,Except.isOk,Except.toBool] at q
end Patchelf.Elf.ClassView.RuntimePathStop
#print axioms Patchelf.Elf.ClassView.RuntimePathStop.retains_relocations
