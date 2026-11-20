import D18FittingRun
open Patchelf.Elf
namespace Patchelf.Research.FittingSlot
theorem predecessorStringTableDecisions (other : DecidableEq StringTable) :
    instDecidableEqStringTable_enroll = other := by
  funext a b
  exact Subsingleton.elim _ _
theorem predecessorDynTagDecisions (other : DecidableEq DynTag) :
    instDecidableEqDynTag_enroll = other := by
  funext a b
  exact Subsingleton.elim _ _
end Patchelf.Research.FittingSlot
