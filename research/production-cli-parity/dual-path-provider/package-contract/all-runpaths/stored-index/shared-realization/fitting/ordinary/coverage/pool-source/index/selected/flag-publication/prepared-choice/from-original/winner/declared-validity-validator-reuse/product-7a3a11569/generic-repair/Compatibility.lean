import OldSource
import Patchelf.CLI.PathOccurrences
open Patchelf Elf ClassView CLI
namespace RepairComparison
open PathVersionPlacement
attribute [local irreducible] layout pathNameSource plan writeAt StoredNeeded.Licensed
  clearSymbolVersionsBytes symbolVersionSource MappedPathSet.initialObjectsAt retainRuntimeRelocations
  PathVersionNeeds.checkAfter validateBytes PathOccurrences.check

theorem specialization (s : PathNameSource) (accept : ByteArray → Except String ByteArray) :
    Before.rawRepair src s out accept clr = repair src s out accept clr := by
  unfold Before.rawRepair repair
  delta Before.rawRepair.match_3 repair.match_3 Before.rawRepair.match_6 writeAt.match_1 Before.rawRepair.match_8 repair.match_5 Before.rawRepair.match_1 repair.match_1
  rfl

theorem clearUnchanged (wanted : List ByteArray) :
    Before.rawClear src wanted = clearVersions src wanted := by
  unfold Before.rawClear clearVersions
  simp only [specialization]
  rfl

theorem guardUnchanged (b : ByteArray) (v : Except ValidateFailure Unit) :
    (do need v.isOk "invalid version placement"; pure b : Except String ByteArray) =
    (match h : v with
     | .ok () => .ok (⟨b,h⟩ : { _x : ByteArray // v = .ok ()})
     | .error _ => .error "invalid version placement" : Except String _).map Subtype.val := by
  cases v with
  | ok u => cases u; rfl
  | error => rfl

theorem keepsFirst (first : PathOccurrences.check src roles raw force out = .error e)
    (failed : PathOccurrences.validatedRepair src roles raw force out = .error later) :
    PathOccurrences.checkOrRepair src roles raw force out = .error e := by
  simp only [PathOccurrences.checkOrRepair,first,failed]

theorem repairedValid (fixed : PathOccurrences.repairVersion src roles raw force out = .ok b) :
    validateBytes b = .ok () := by
  unfold PathOccurrences.repairVersion at fixed
  cases h : PathOccurrences.validatedRepair src roles raw force out with
  | error e => rw [h] at fixed; cases fixed
  | ok v => rw [h] at fixed; cases fixed; exact v.property
end RepairComparison
